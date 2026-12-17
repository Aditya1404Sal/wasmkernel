#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
"""Draws the wasmkernel logo from the pixel grids below and writes its SVG files.

The mark is a chip with WA (WebAssembly) on its face and a shell prompt below:
Linux on WebAssembly. Run from anywhere: python3 assets/make-logo.py [--preview].
--preview also writes preview-light.png and preview-dark.png (not kept in git).
"""
import os, struct, sys, zlib

OUT = os.path.dirname(os.path.abspath(__file__))
PREVIEW = '--preview' in sys.argv[1:]

# o outline, b body, h light edge, s dark edge, p q pins, k screen, g prompt, W letters,
# v and t the two halves of the word.
PAL = {
    'light': {'o': '#1B1035', 'b': '#6A4BFF', 'h': '#9C86FF', 's': '#4A2FD6', 'p': '#C7CCD6', 'q': '#6F7A8F',
              'k': '#0E0A1F', 'g': '#5BF28C', 'W': '#FFFFFF', 'v': '#6A4BFF', 't': '#1B1035'},
    'dark': {'o': '#1B1035', 'b': '#6A4BFF', 'h': '#9C86FF', 's': '#4A2FD6', 'p': '#C7CCD6', 'q': '#6F7A8F',
             'k': '#0E0A1F', 'g': '#5BF28C', 'W': '#FFFFFF', 'v': '#A08CFF', 't': '#F2F0FF'},
}

N = 28
g = [['.'] * N for _ in range(N)]


def blit(bitmap, x0, y0, color):
    for y, r in enumerate(bitmap):
        for x, ch in enumerate(r):
            if ch == '#':
                g[y0 + y][x0 + x] = color


# pins: 2 wide, 3 long, four on each side, none in the middle of the top (the notch)
for a in (5, 9, 17, 21):
    for t in range(3):
        g[t][a] = 'p'; g[t][a + 1] = 'q'
        g[N - 3 + t][a] = 'p'; g[N - 3 + t][a + 1] = 'q'
        g[a][t] = 'p'; g[a + 1][t] = 'q'
        g[a][N - 3 + t] = 'p'; g[a + 1][N - 3 + t] = 'q'
# the body: outline with cut corners, light top-left, dark bottom-right, a notch on top
for i in range(4, 24):
    g[3][i] = g[24][i] = g[i][3] = g[i][24] = 'o'
for y in range(4, 24):
    for x in range(4, 24):
        g[y][x] = 'h' if (y == 4 or x == 4) else 's' if (y == 23 or x == 23) else 'b'
g[4][23] = 'b'; g[23][4] = 'b'
g[3][13] = g[3][14] = '.'; g[4][13] = g[4][14] = 'o'
# WA
W = ["##...##", "##...##", "##.#.##", "##.#.##", "#######", ".##.##.", ".#...#."]
A = [".#####.", "##...##", "##...##", "#######", "##...##", "##...##", "##...##"]
blit([w + '..' + a for w, a in zip(W, A)], 6, 6, 'W')
# the recessed screen with the prompt >_
for y in range(15, 23):
    for x in range(6, 22):
        g[y][x] = 's' if (y == 15 or x == 6) else 'h' if (y == 22 or x == 21) else 'k'
g[15][21] = 'b'; g[22][6] = 'b'
blit(["##......", ".##.....", "..##....", ".##.....", "##..####"], 10, 16, 'g')
MARK = [''.join(r) for r in g]

FONT = {
    'w': ["#...#", "#...#", "#.#.#", "#.#.#", ".#.#."], 'a': [".###.", "....#", ".####", "#...#", ".####"],
    's': [".####", "#....", ".###.", "....#", "####."], 'm': ["##.#.", "#.#.#", "#.#.#", "#.#.#", "#.#.#"],
    'e': [".###.", "#...#", "#####", "#....", ".###."], 'r': ["#.##.", "##..#", "#....", "#....", "#...."],
    'n': ["#.##.", "##..#", "#...#", "#...#", "#...#"], 'k': ["#...", "#...", "#..#", "#.#.", "##..", "#.#.", "#..#"],
    'l': ["##.", ".#.", ".#.", ".#.", ".#.", ".#.", "###"],
}


def word(text, color):
    rows = [''] * 7
    for i, ch in enumerate(text):
        gl = FONT[ch]
        if len(gl) == 5:
            gl = ['.' * len(gl[0])] * 2 + gl
        for r in range(7):
            rows[r] += ('.' if i else '') + gl[r].replace('#', color)
    return rows


WORD = [a + '.' + b for a, b in zip(word('wasm', 'v'), word('kernel', 't'))]


def stacked():
    width = max(len(WORD[0]), N) + 4
    canvas = [['.'] * width for _ in range(N + 4 + 7)]
    mx = (width - N) // 2
    for y, r in enumerate(MARK):
        for x, c in enumerate(r):
            canvas[y][mx + x] = c
    wx = (width - len(WORD[0])) // 2
    for y, r in enumerate(WORD):
        for x, c in enumerate(r):
            canvas[N + 4 + y][wx + x] = c
    return [''.join(r) for r in canvas]


def svg(rows, pal, scale, title):
    h, w = len(rows), len(rows[0])
    out = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d" '
           'shape-rendering="crispEdges" role="img" aria-label="%s">' % (w, h, w * scale, h * scale, title),
           '<title>%s</title>' % title]
    for color in sorted(set(''.join(rows)) - {'.'}):
        d = []
        for y, r in enumerate(rows):
            x = 0
            while x < w:
                if r[x] == color:
                    x0 = x
                    while x < w and r[x] == color:
                        x += 1
                    d.append('M%d %dh%dv1h-%dz' % (x0, y, x - x0, x - x0))
                else:
                    x += 1
        out.append('<path fill="%s" d="%s"/>' % (pal[color], ''.join(d)))
    out.append('</svg>')
    return '\n'.join(out) + '\n'


def png(rows, pal, scale, bg, path):
    h, w = len(rows), len(rows[0])
    pad = 2

    def rgb(hx):
        return bytes(int(hx[i:i + 2], 16) for i in (1, 3, 5))

    raw = bytearray()
    for y in range(-pad, h + pad):
        for _ in range(scale):
            raw.append(0)
            for x in range(-pad, w + pad):
                c = rows[y][x] if 0 <= y < h and 0 <= x < w else '.'
                raw += (rgb(bg) if c == '.' else rgb(pal[c])) * scale

    def chunk(t, d):
        return struct.pack('>I', len(d)) + t + d + struct.pack('>I', zlib.crc32(t + d) & 0xffffffff)

    size = struct.pack('>IIBBBBB', (w + 2 * pad) * scale, (h + 2 * pad) * scale, 8, 2, 0, 0, 0)
    with open(path, 'wb') as f:
        f.write(b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', size) + chunk(b'IDAT', zlib.compress(bytes(raw), 9))
                + chunk(b'IEND', b''))


logo = stacked()
for mode in ('light', 'dark'):
    with open(os.path.join(OUT, 'wasmkernel-logo-%s.svg' % mode), 'w') as f:
        f.write(svg(logo, PAL[mode], 8, 'wasmkernel'))
with open(os.path.join(OUT, 'wasmkernel-mark.svg'), 'w') as f:
    f.write(svg(MARK, PAL['light'], 16, 'wasmkernel'))
if PREVIEW:
    png(logo, PAL['light'], 10, '#FFFFFF', os.path.join(OUT, 'preview-light.png'))
    png(logo, PAL['dark'], 10, '#0D1117', os.path.join(OUT, 'preview-dark.png'))
