// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! A command's output stream as the guest's `stream<u8>`.

use std::pin::Pin;
use std::task::{Context, Poll};

use wasmkernel_sandbox::OutputStream;
use wasmtime::component::{Destination, StreamProducer, StreamResult};
use wasmtime::{AsContextMut as _, StoreContextMut};

/// The most bytes one read hands a host reader.
const READ_CHUNK: usize = 64 << 10;

/// Reads only while the guest reads, so an unread command stalls within its pipe. The stream
/// holds its share of the command's guard, so it goes with the guest's handle.
pub(crate) struct ByteProducer {
    stream: OutputStream,
}

impl ByteProducer {
    pub(crate) fn new(stream: OutputStream) -> ByteProducer {
        ByteProducer { stream }
    }
}

impl<D> StreamProducer<D> for ByteProducer {
    type Item = u8;
    type Buffer = Option<u8>;

    fn poll_produce<'a>(
        self: Pin<&mut Self>,
        cx: &mut Context<'_>,
        mut store: StoreContextMut<'a, D>,
        dst: Destination<'a, Self::Item, Self::Buffer>,
        finish: bool,
    ) -> Poll<wasmtime::Result<StreamResult>> {
        // A zero-length read asks only for readiness: say ready, read on the next one.
        if dst.remaining(store.as_context_mut()) == Some(0) {
            return Poll::Ready(Ok(StreamResult::Completed));
        }
        let mut dst = dst.as_direct(store, READ_CHUNK);
        match self.get_mut().stream.poll_read(cx, dst.remaining()) {
            // A failed stream ends too: the end future tells why.
            Poll::Ready(Ok(0) | Err(_)) => Poll::Ready(Ok(StreamResult::Dropped)),
            Poll::Ready(Ok(n)) => {
                dst.mark_written(n);
                Poll::Ready(Ok(StreamResult::Completed))
            }
            Poll::Pending if finish => Poll::Ready(Ok(StreamResult::Cancelled)),
            Poll::Pending => Poll::Pending,
        }
    }
}
