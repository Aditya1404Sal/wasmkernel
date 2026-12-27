# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
#
# The sandbox server (router and sandboxes modes) with the pinned kernel set. Build from the
# repository root, for both architectures:
#
#   docker buildx build --platform linux/arm64,linux/amd64 -f deploy/Dockerfile .

FROM rust:1.95-bookworm AS build
ARG TARGETARCH
WORKDIR /src
COPY . .
RUN --mount=type=cache,target=/usr/local/cargo/registry,id=wasmkernel-server-registry-${TARGETARCH} \
    --mount=type=cache,target=/src/target,id=wasmkernel-server-target-${TARGETARCH} \
    cargo build --release -p wasmkernel-server --locked \
    && install -D target/release/wasmkernel-server /out/wasmkernel-server

FROM debian:bookworm-slim AS kernels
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
