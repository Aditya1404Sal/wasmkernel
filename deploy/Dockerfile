# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# The sandbox server (router and sandboxes modes) with the pinned kernel set. Build from the
# repository root, for both architectures, into the local image store (a multi-platform --load
# needs the containerd image store; without it, build one platform at a time):
#
#   docker buildx build --platform linux/arm64,linux/amd64 -f deploy/Dockerfile \
#       -t wasmkernel-server:dev --load .

FROM rust:1.95-bookworm AS build
ARG TARGETARCH
WORKDIR /src
COPY . .
RUN --mount=type=cache,target=/usr/local/cargo/registry,id=wasmkernel-server-registry-${TARGETARCH} \
    --mount=type=cache,target=/src/target,id=wasmkernel-server-target-${TARGETARCH} \
    cargo build --release -p wasmkernel-server --locked \
    && install -D target/release/wasmkernel-server /out/wasmkernel-server

# The kernel files are wasm, the same for every platform: fetched once, on the build's own.
FROM --platform=$BUILDPLATFORM debian:bookworm-slim AS kernels
RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl \
    && rm -rf /var/lib/apt/lists/*
COPY deploy/fetch-kernels.sh /deploy/fetch-kernels.sh
COPY kernel/SHA256SUMS.R /kernel/SHA256SUMS.R
RUN sh /deploy/fetch-kernels.sh /kernels/d972500-d7.1-wkcpu.2-vdso.2-fence.1

FROM debian:bookworm-slim AS run
RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/*
COPY --from=build /out/wasmkernel-server /usr/local/bin/wasmkernel-server
COPY --from=kernels /kernels /opt/wasmkernel/kernels
ENTRYPOINT ["wasmkernel-server"]
