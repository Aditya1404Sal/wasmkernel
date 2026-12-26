// SPDX-License-Identifier: MIT
// Copyright (C) 2026 unkernel contributors

//! Base64 (RFC 4648): the standard form with padding, which the HTTP API carries stdin and
//! output in, and the URL form without padding, which a JWT's parts are in. This is small enough
//! not to need a crate.

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const URL_ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

pub fn encode(bytes: &[u8]) -> String {
    encode_with(bytes, ALPHABET, true)
}

/// The URL form, without padding.
pub fn encode_url(bytes: &[u8]) -> String {
    encode_with(bytes, URL_ALPHABET, false)
}

fn encode_with(bytes: &[u8], alphabet: &[u8; 64], pad: bool) -> String {
    let mut out = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let n = chunk
            .iter()
            .enumerate()
            .fold(0u32, |n, (i, b)| n | u32::from(*b) << (16 - 8 * i));
        for i in 0..4 {
            if i <= chunk.len() {
                out.push(alphabet[(n >> (18 - 6 * i) & 63) as usize] as char);
            } else if pad {
                out.push('=');
            }
        }
    }
    out
}

/// None for a character outside the alphabet, a bad length or bad padding.
pub fn decode(text: &str) -> Option<Vec<u8>> {
    let bytes = text.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return None;
    }
    let pad = bytes.iter().rev().take_while(|b| **b == b'=').count();
    if pad > 2 {
        return None;
    }
    decode_with(&bytes[..bytes.len() - pad], ALPHABET, false)
}

/// The URL form without padding. None also for a spelling whose spare bits are not 0, so each
/// byte string has one spelling.
pub fn decode_url(text: &str) -> Option<Vec<u8>> {
    decode_with(text.as_bytes(), URL_ALPHABET, true)
}

/// Unpadded text; `strict` refuses spare bits that are not 0.
fn decode_with(bytes: &[u8], alphabet: &[u8; 64], strict: bool) -> Option<Vec<u8>> {
    if bytes.len() % 4 == 1 {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3 + 2);
    for chunk in bytes.chunks(4) {
        let mut n = 0u32;
        for b in chunk {
            let v = alphabet.iter().position(|a| a == b)? as u32;
            n = n << 6 | v;
        }
        n <<= 6 * (4 - chunk.len()) as u32;
        let keep = chunk.len() * 6 / 8;
        if strict && n & ((1 << (24 - 8 * keep)) - 1) != 0 {
            return None;
        }
        out.extend_from_slice(&n.to_be_bytes()[1..1 + keep]);
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips_and_matches_the_rfc_vectors() {
        for (plain, coded) in [
            ("", ""),
            ("f", "Zg=="),
            ("fo", "Zm8="),
            ("foo", "Zm9v"),
            ("foob", "Zm9vYg=="),
            ("fooba", "Zm9vYmE="),
            ("foobar", "Zm9vYmFy"),
        ] {
            assert_eq!(encode(plain.as_bytes()), coded);
            assert_eq!(decode(coded).unwrap(), plain.as_bytes());
        }
        let all: Vec<u8> = (0..=255).collect();
        assert_eq!(decode(&encode(&all)).unwrap(), all);
    }

    #[test]
    fn bad_input_is_refused() {
        for bad in ["Zg=", "Z", "Zg==Zg==", "Zm9v!A==", "=Zg=", "Zm9=Zm9v"] {
            assert_eq!(decode(bad), None, "{bad}");
        }
    }

    #[test]
    fn url_form_round_trips_without_padding() {
        for (plain, coded) in [
            ("", ""),
            ("f", "Zg"),
            ("fo", "Zm8"),
            ("foo", "Zm9v"),
            ("foob", "Zm9vYg"),
            ("fooba", "Zm9vYmE"),
            ("foobar", "Zm9vYmFy"),
        ] {
            assert_eq!(encode_url(plain.as_bytes()), coded);
            assert_eq!(decode_url(coded).unwrap(), plain.as_bytes());
        }
        // The two characters that differ from the standard alphabet.
        assert_eq!(encode_url(&[0xfb, 0xff]), "-_8");
        assert_eq!(decode_url("-_8").unwrap(), [0xfb, 0xff]);
        let all: Vec<u8> = (0..=255).collect();
        assert_eq!(decode_url(&encode_url(&all)).unwrap(), all);
    }

    #[test]
    fn url_form_refuses_padding_the_standard_alphabet_and_a_second_spelling() {
        // "Zh" and "Zg" would both read as "f": only the spelling with zero spare bits passes.
        for bad in [
            "Zg==", "Zm8=", "+/8", "Z", "Zm9vY", "Zh", "Zm9", "Zm9vYn", "Zg.", " Zg",
        ] {
            assert_eq!(decode_url(bad), None, "{bad}");
        }
    }
}
