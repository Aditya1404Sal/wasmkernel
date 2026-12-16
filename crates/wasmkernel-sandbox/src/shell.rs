// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The shell state (part 1's O6): the working folder, the variables and the umask stay from one
//! command to the next, with no shell that outlives its command.
//!
//! Each command is `/bin/sh -c WRAPPER`: it loads its user's state file, applies the call's cwd and
//! env, runs the script, and an `EXIT` trap writes the state back. A command killed for its time
//! limit or by an interrupt runs no trap, so the state from before it stays; with commands at once,
//! the last to end wins.

use wasmkernel::Command;

use crate::command::{Cmd, user_of};

/// Part 1's wrapper after its first line. Busybox ash, as `sh -c WRAPPER sh SCRIPT FRESH CWD
/// K=V...`; the script runs from a function on line 2, so ash numbers its lines from 1 in errors.
const WRAPPER_REST: &str = r#"__wcs_run() { eval "$__wcs_c"; }
if [ "$2" != 1 ] && [ -f "$__wcs_s" ] && [ ! -h "$__wcs_s" ] && [ -O "$__wcs_s" ]; then
	command . "$__wcs_s"
fi
if [ -n "$3" ]; then
	cd -- "$3" || exit 1
fi
__wcs_c=$1
shift 3
for __wcs_e in "$@"; do
	export "$__wcs_e"
done
unset __wcs_e
__wcs_end() {
	__wcs_x=$?
	set +e +u +x +v +C
	if __wcs_t=$(command -p mktemp "$__wcs_s.XXXXXX"); then
		(
			command cd -P .
			__wcs_d=$PWD
			unset BB_ASH_VERSION FUNCNAME HOSTNAME IFS LINENO OLDPWD OPTIND PPID PWD \
				RANDOM SHLVL _ __wcs_c __wcs_s __wcs_t __wcs_x
			set
			export -p
			command printf 'umask '
			command umask
			command printf '%s\n' 'cd -- "$__wcs_d" 2>/dev/null; unset __wcs_d'
		) >"$__wcs_t" && command -p mv -f "$__wcs_t" "$__wcs_s" ||
			command -p rm -f "$__wcs_t"
	fi
	exit "$__wcs_x"
}
trap '{ __wcs_end; } 2>/dev/null' EXIT
__wcs_run
"#;

/// The wrapper keeping the state in `dir` (`Config::check` allows only `[A-Za-z0-9/._-]` there).
fn wrapper(dir: &str) -> String {
    format!("__wcs_s={dir}/state.${{USER:-$(id -un)}}\n{WRAPPER_REST}")
}

/// The command's script in its user's shell state, kept in `state_dir`.
pub(crate) fn wrapped(cmd: &Cmd, state_dir: &str) -> Command {
    Command::new("/bin/sh")
        .args(["-c", wrapper(state_dir).as_str(), "sh", cmd.script.as_str()])
        .arg(if cmd.fresh { "1" } else { "0" })
        .arg(cmd.cwd.as_deref().unwrap_or_default())
        .args(cmd.env.iter().map(|(key, value)| format!("{key}={value}")))
        .user(user_of(cmd.who))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Part 1's `WRAPPER`, as `wash-runtime` had it.
    const PART_1: &str = r#"__wcs_s=/run/wasmcloud-sandbox/state.${USER:-$(id -un)}
__wcs_run() { eval "$__wcs_c"; }
if [ "$2" != 1 ] && [ -f "$__wcs_s" ] && [ ! -h "$__wcs_s" ] && [ -O "$__wcs_s" ]; then
	command . "$__wcs_s"
fi
if [ -n "$3" ]; then
	cd -- "$3" || exit 1
fi
__wcs_c=$1
shift 3
for __wcs_e in "$@"; do
	export "$__wcs_e"
done
unset __wcs_e
__wcs_end() {
	__wcs_x=$?
	set +e +u +x +v +C
	if __wcs_t=$(command -p mktemp "$__wcs_s.XXXXXX"); then
		(
			command cd -P .
			__wcs_d=$PWD
			unset BB_ASH_VERSION FUNCNAME HOSTNAME IFS LINENO OLDPWD OPTIND PPID PWD \
				RANDOM SHLVL _ __wcs_c __wcs_s __wcs_t __wcs_x
			set
			export -p
			command printf 'umask '
			command umask
			command printf '%s\n' 'cd -- "$__wcs_d" 2>/dev/null; unset __wcs_d'
		) >"$__wcs_t" && command -p mv -f "$__wcs_t" "$__wcs_s" ||
			command -p rm -f "$__wcs_t"
	fi
	exit "$__wcs_x"
}
trap '{ __wcs_end; } 2>/dev/null' EXIT
__wcs_run
"#;

    #[test]
    fn the_wrapper_is_part_1s_with_the_configs_folder() {
        assert_eq!(wrapper("/run/wasmcloud-sandbox"), PART_1);
        let text = wrapper("/run/wasmkernel-sandbox");
        let mut lines = text.lines().collect::<Vec<_>>();
        assert_eq!(
            lines.first().copied(),
            Some("__wcs_s=/run/wasmkernel-sandbox/state.${USER:-$(id -un)}")
        );
        assert_eq!(
            lines.get(1).copied(),
            Some(r#"__wcs_run() { eval "$__wcs_c"; }"#)
        );
        assert_eq!(lines.pop(), Some("__wcs_run"));
    }

    #[test]
    fn the_script_and_the_call_are_arguments_not_shell_text() {
        let cmd = Cmd::new("echo '$A'")
            .fresh()
            .cwd("/a'b c")
            .env("A", "x y\n'z")
            .root();
        let shown = format!("{:?}", wrapped(&cmd, "/run/s"));
        let args = r#""sh", "echo '$A'", "1", "/a'b c", "A=x y\n'z"]"#;
        assert!(shown.contains(args), "{shown}");
        assert!(shown.contains(r#"user: Some(Name("root"))"#), "{shown}");
        assert!(
            shown.contains("cwd: None") && shown.contains("env_keys: []"),
            "{shown}"
        );
        assert!(shown.contains("__wcs_s=/run/s/state."), "{shown}");

        let shown = format!("{:?}", wrapped(&Cmd::new("echo '$A'"), "/run/s"));
        assert!(shown.contains(r#""sh", "echo '$A'", "0", ""]"#), "{shown}");
        assert!(shown.contains(r#"user: Some(Name("user"))"#), "{shown}");
    }
}
