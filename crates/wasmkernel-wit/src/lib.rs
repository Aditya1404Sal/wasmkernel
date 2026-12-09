// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! The wasmkernel wit crate.

#![forbid(unsafe_code)]

/// The WIT of `wasmkernel:sandbox@0.1.0`.
pub const WIT: &str = include_str!("../wit/sandbox.wit");

#[cfg(test)]
mod tests {
    use super::WIT;

    #[test]
    fn the_wit_is_part_1s_with_three_changes() {
        assert!(WIT.starts_with("package wasmkernel:sandbox@0.1.0;"));
        assert!(WIT.contains(
            "fork: async func(name: sandbox-name, new-name: sandbox-name) -> result<_, error>;"
        ));
        assert!(!WIT.contains("the plugin"));
        let (_, sandboxes) = WIT.split_once("interface sandboxes").expect("interface");
        let (sandboxes, _) = sandboxes.split_once("world sandbox").expect("world");
        let funcs = sandboxes
            .lines()
            .filter(|l| l.contains(": async func("))
            .count();
        assert_eq!(funcs, 11);
    }

    #[test]
    fn the_wasmcloud_copy_differs_only_in_the_package_line() {
        let copy = include_str!("../../wasmkernel-guest/wit-wasmcloud/sandbox.wit");
        let (first, rest) = copy.split_once('\n').expect("a line");
        assert_eq!(first, "package wasmcloud:sandbox@0.1.0;");
        let (_, wit_rest) = WIT.split_once('\n').expect("a line");
        assert_eq!(rest, wit_rest);
    }
}
