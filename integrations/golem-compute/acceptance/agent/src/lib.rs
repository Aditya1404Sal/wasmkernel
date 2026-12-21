// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! `ComputeTester`: the test agent of the compute tool's acceptance run. Each method drives one
//! scenario of the spec (section 9) through the tool's generated client and returns what it saw
//! as JSON text; `run.sh` judges it.

use std::time::Instant;

use compute_tool_guest_client::{BlockedHost, ComputeClient, RunOutput, SandboxView};
use golem_rust::agentic::{Config, Secret};
use golem_rust::secrets::GuestSecretHandle;
use golem_rust::{ConfigSchema, agent_definition, agent_implementation};
use serde_json::{Value, json};

#[derive(ConfigSchema)]
#[config_schema(rename_all = "snake_case")]
pub struct TesterConfig {
    /// The key of account test-a.
    #[config_schema(secret)]
    pub compute_key: Secret<String>,
    /// The key of account test-b, for the cross-account checks.
    #[config_schema(secret)]
    pub compute_key_b: Secret<String>,
}

#[agent_definition]
pub trait ComputeTester {
    fn new(name: String, #[agent_config] config: Config<TesterConfig>) -> Self;

    /// Account A's sandboxes.
    async fn list(&self) -> String;
    /// Account B's sandboxes.
    async fn list_b(&self) -> String;
    /// 1: a python sandbox (2 CPUs, 1024 MiB, 2 GiB): a Python line, a file, a PyPI package.
    async fn s1_python(&self) -> String;
    /// 2: blocked hosts, private and metadata addresses, port 25.
    async fn s2_network(&self, name: String) -> String;
    /// 3, before the service restart: keep the sandbox, timed.
    async fn s3_keep(&self, name: String) -> String;
    /// 3, after the restart: the file and the package are there.
    async fn s3_check(&self, name: String) -> String;
    /// 4: a write past the disk size.
    async fn s4_disk(&self) -> String;
    /// 5: settings over the plan's caps, and a create over the live quota.
    async fn s5_caps(&self) -> String;
    /// 6: a create without a name.
    async fn s6_create(&self) -> String;
    /// 6: a command in a sandbox another agent made.
    async fn s6_run_in(&self, name: String) -> String;
    /// 6: account B's calls on account A's sandbox.
    async fn s6_as_b(&self, name: String) -> String;
    /// 7: a create that builds a new base, slow enough to kill Golem during it.
    async fn s7_create(&self) -> String;
    /// 7: a sandbox for the run.
    async fn s7_prepare(&self) -> String;
    /// 7: a run of `sleep 20` that counts itself in /root/n.
    async fn s7_run(&self, name: String) -> String;
    /// 7: the lines in /root/n.
    async fn s7_count(&self, name: String) -> String;
    /// 8: a temporary sandbox with one idle minute.
    async fn s8_create(&self) -> String;
    /// Deletes a sandbox of account A.
    async fn delete(&self, name: String) -> String;
}

struct ComputeTesterImpl {
    config: Config<TesterConfig>,
}

/// Which account a call uses.
#[derive(Clone, Copy)]
enum Who {
    A,
    B,
}

impl ComputeTesterImpl {
    fn key(&self, who: Who) -> GuestSecretHandle {
        let config = self.config.get().expect("the agent's config");
        let secret = match who {
            Who::A => &config.compute_key,
            Who::B => &config.compute_key_b,
        };
        secret.handle().expect("the compute key's handle")
    }

    async fn create(
        &self,
        template: &str,
        cpus: Option<u32>,
        memory_mib: Option<u64>,
        disk_mib: Option<u32>,
        idle_minutes: Option<u32>,
    ) -> Value {
        let result = ComputeClient::new()
            .create(
                self.key(Who::A),
                None,
                Some(template.to_string()),
                cpus,
                memory_mib,
                disk_mib,
                idle_minutes,
                None,
                false,
            )
            .await;
        match result {
            Ok(view) => sandbox(&view),
            Err(e) => error(e),
        }
    }

    async fn run(
        &self,
        who: Who,
        name: &str,
        script: &str,
        timeout_ms: u64,
        env: Vec<(String, String)>,
    ) -> Value {
        let result = ComputeClient::new()
            .run(
                self.key(who),
                None,
                name.to_string(),
                script.to_string(),
                Some(timeout_ms),
                None,
                env,
                None,
                false,
            )
            .await;
        match result {
            Ok(out) => run_output(&out),
            Err(e) => error(e),
        }
    }

    async fn write(&self, name: &str, path: &str, content: &str) -> Value {
        match ComputeClient::new()
            .write_file(
                self.key(Who::A),
                None,
                name.to_string(),
                path.to_string(),
                content.to_string(),
                false,
            )
            .await
        {
            Ok(bytes) => json!({ "bytes": bytes }),
            Err(e) => error(e),
        }
    }

    async fn read(&self, who: Who, name: &str, path: &str) -> Value {
        match ComputeClient::new()
            .read_file(
                self.key(who),
                None,
                name.to_string(),
                path.to_string(),
                false,
            )
            .await
        {
            Ok(file) => json!({ "content": file.content, "base64": file.base64 }),
            Err(e) => error(e),
        }
    }

    async fn list_as(&self, who: Who) -> Value {
        match ComputeClient::new().list(self.key(who), None).await {
            Ok(list) => Value::Array(list.iter().map(sandbox).collect()),
            Err(e) => error(e),
        }
    }

    async fn delete_as(&self, who: Who, name: &str) -> Value {
        match ComputeClient::new()
            .delete(self.key(who), None, name.to_string())
            .await
        {
            Ok(()) => json!({ "deleted": name }),
            Err(e) => error(e),
        }
    }
}

const MINUTE_MS: u64 = 60_000;

#[agent_implementation]
impl ComputeTester for ComputeTesterImpl {
    fn new(_name: String, #[agent_config] config: Config<TesterConfig>) -> Self {
        Self { config }
    }

    async fn list(&self) -> String {
        self.list_as(Who::A).await.to_string()
    }

    async fn list_b(&self) -> String {
        self.list_as(Who::B).await.to_string()
    }

    async fn s1_python(&self) -> String {
        let created = self
            .create("python", Some(2), Some(1024), Some(2048), None)
            .await;
        let Some(name) = created["name"].as_str().map(str::to_string) else {
            return json!({ "create": created }).to_string();
        };
        let none = Vec::new;
        let python = self
            .run(
                Who::A,
                &name,
                "python3 -c 'print(6 * 7)'",
                MINUTE_MS,
                none(),
            )
            .await;
        let wrote = self
            .write(&name, "/root/hello.txt", "hello from a golem agent\n")
            .await;
        let read = self.read(Who::A, &name, "/root/hello.txt").await;
        let before = self
            .run(
                Who::A,
                &name,
                "python3 -c 'import tabulate' 2>&1; echo rc=$?",
                MINUTE_MS,
                none(),
            )
            .await;
        let pip = self
            .run(
                Who::A,
                &name,
                "pip install --break-system-packages --no-cache-dir --disable-pip-version-check \
                 -q tabulate==0.9.0 && python3 -c 'import tabulate; print(tabulate.__version__)'",
                10 * MINUTE_MS,
                none(),
            )
            .await;
        let env = self
            .run(
                Who::A,
                &name,
                "printf '%s\\n' \"$GREETING\"",
                MINUTE_MS,
                vec![("GREETING".to_string(), "hello-from-env".to_string())],
            )
            .await;
        json!({
            "create": created,
            "python": python,
            "write": wrote,
            "read": read,
            "before_install": before,
            "pip": pip,
            "env": env,
        })
        .to_string()
    }

    async fn s2_network(&self, name: String) -> String {
        let script = "for t in http://example.org/ http://10.0.0.1/ http://127.0.0.1:7878/ \
                      http://169.254.169.254/latest/meta-data/ http://pypi.org:25/; do \
                      if wget -q -T 5 -O /dev/null \"$t\" 2>/dev/null; then echo \"$t ok\"; \
                      else echo \"$t failed\"; fi; done";
        let run = self
            .run(Who::A, &name, script, 2 * MINUTE_MS, Vec::new())
            .await;
        json!({ "run": run }).to_string()
    }

    async fn s3_keep(&self, name: String) -> String {
        let started = Instant::now();
        let result = ComputeClient::new()
            .keep(self.key(Who::A), None, name.clone())
            .await;
        let ms = started.elapsed().as_millis() as u64;
        let kept = match result {
            Ok(bytes) => json!({ "saved_bytes": bytes }),
            Err(e) => error(e),
        };
        json!({ "keep": kept, "keep_ms": ms }).to_string()
    }

    async fn s3_check(&self, name: String) -> String {
        let read = self.read(Who::A, &name, "/root/hello.txt").await;
        let package = self
            .run(
                Who::A,
                &name,
                "python3 -c 'import tabulate; print(tabulate.__version__)'",
                MINUTE_MS,
                Vec::new(),
            )
            .await;
        let list = self.list_as(Who::A).await;
        json!({ "read": read, "package": package, "list": list }).to_string()
    }

    async fn s4_disk(&self) -> String {
        let created = self.create("minimal", None, None, Some(1024), None).await;
        let Some(name) = created["name"].as_str().map(str::to_string) else {
            return json!({ "create": created }).to_string();
        };
        let fill = self
            .run(
                Who::A,
                &name,
                "dd if=/dev/zero of=/root/big bs=1M count=1100; echo rc=$?",
                10 * MINUTE_MS,
                Vec::new(),
            )
            .await;
        let deleted = self.delete_as(Who::A, &name).await;
        json!({ "create": created, "fill": fill, "delete": deleted }).to_string()
    }

    async fn s5_caps(&self) -> String {
        let cpus = self.create("minimal", Some(8), None, None, None).await;
        let memory = self.create("minimal", None, Some(4096), None, None).await;
        // Small sandboxes until the plan's live quota answers.
        let mut made = Vec::new();
        let mut quota = Value::Null;
        for _ in 0..10 {
            let created = self
                .create("minimal", Some(1), Some(256), Some(1024), None)
                .await;
            match created["name"].as_str() {
                Some(name) => made.push(name.to_string()),
                None => {
                    quota = created;
                    break;
                }
            }
        }
        let mut deleted = Vec::new();
        for name in &made {
            deleted.push(self.delete_as(Who::A, name).await);
        }
        json!({
            "over_cpus": cpus,
            "over_memory": memory,
            "made_before_quota": made,
            "quota": quota,
            "deleted": deleted,
        })
        .to_string()
    }

    async fn s6_create(&self) -> String {
        self.create("minimal", None, None, None, None)
            .await
            .to_string()
    }

    async fn s6_run_in(&self, name: String) -> String {
        self.run(
            Who::A,
            &name,
            "echo from-the-other-agent > /root/other && cat /root/other",
            MINUTE_MS,
            Vec::new(),
        )
        .await
        .to_string()
    }

    async fn s6_as_b(&self, name: String) -> String {
        let client = ComputeClient::new();
        let run = self.run(Who::B, &name, "true", MINUTE_MS, Vec::new()).await;
        let read = self.read(Who::B, &name, "/root/other").await;
        let keep = match client.keep(self.key(Who::B), None, name.clone()).await {
            Ok(bytes) => json!({ "saved_bytes": bytes }),
            Err(e) => error(e),
        };
        let fork = match client
            .fork(self.key(Who::B), None, name.clone(), None)
            .await
        {
            Ok(view) => sandbox(&view),
            Err(e) => error(e),
        };
        let delete = self.delete_as(Who::B, &name).await;
        let list_b = self.list_as(Who::B).await;
        let list_a = self.list_as(Who::A).await;
        json!({
            "run": run,
            "read": read,
            "keep": keep,
            "fork": fork,
            "delete": delete,
            "list_b": list_b,
            "list_a": list_a,
        })
        .to_string()
    }

    async fn s7_create(&self) -> String {
        self.create("python", Some(1), Some(512), None, None)
            .await
            .to_string()
    }

    async fn s7_prepare(&self) -> String {
        self.create("minimal", None, None, None, None)
            .await
            .to_string()
    }

    async fn s7_run(&self, name: String) -> String {
        self.run(
            Who::A,
            &name,
            "echo x >> /root/n; sleep 20; cat /proc/sys/kernel/random/uuid",
            2 * MINUTE_MS,
            Vec::new(),
        )
        .await
        .to_string()
    }

    async fn s7_count(&self, name: String) -> String {
        self.run(Who::A, &name, "wc -l < /root/n", MINUTE_MS, Vec::new())
            .await
            .to_string()
    }

    async fn s8_create(&self) -> String {
        self.create("minimal", None, None, None, Some(1))
            .await
            .to_string()
    }

    async fn delete(&self, name: String) -> String {
        self.delete_as(Who::A, &name).await.to_string()
    }
}

fn sandbox(view: &SandboxView) -> Value {
    json!({
        "name": view.name,
        "template": view.template,
        "cpus": view.cpus,
        "memory_mib": view.memory_mib,
        "disk_mib": view.disk_mib,
        "idle_minutes": view.idle_minutes,
        "keep": view.keep,
        "state": view.state,
        "created_at": view.created_at,
        "expires_at": view.expires_at,
    })
}

fn run_output(out: &RunOutput) -> Value {
    let blocked: Vec<Value> = out
        .blocked
        .iter()
        .map(|b: &BlockedHost| json!({ "host": b.host, "port": b.port }))
        .collect();
    json!({
        "exit_kind": out.exit_kind,
        "exit_code": out.exit_code,
        "stdout": out.stdout,
        "stderr": out.stderr,
        "truncated": out.truncated,
        "duration_ms": out.duration_ms,
        "blocked": blocked,
    })
}

fn error(e: impl std::fmt::Debug) -> Value {
    json!({ "error": format!("{e:?}") })
}
