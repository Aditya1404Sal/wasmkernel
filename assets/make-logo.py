#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
"""Draws the wasmkernel mark from the pixel grid below and writes the logo's SVG files.

The mark is a CPU on its green board: a gold frame with legs to the board's pads, around a
purple chip with a sparkly gold WA (WebAssembly) and a green shell prompt below it:
Linux on WebAssembly, in gold, green and purple.
The WA is the wasmdroid mascot's, in the shape of the WebAssembly logo's letters. The logo puts
the name below the mark, in two colours, from the outlines in wordmark.json (see make-wordmark.py).
Run from anywhere: python3 assets/make-logo.py.
"""
import json, os

OUT = os.path.dirname(os.path.abspath(__file__))

PAL = {
    'S': '#287741', 'M': '#41AA63', 'R': '#0C3118',  # the board, in the prompt's hue: body, soft inner edge, outline
    'Y': '#FFE28A', 'G': '#E9B23B', 'D': '#B27A1C', 'U': '#5B3A0B',  # gold: light, base, dark, outline
    'q': '#FFF8DC',  # a glint in the gold
    'o': '#1B1035', 'b': '#6A4BFF', 'h': '#9C86FF', 's': '#4A2FD6',  # the chip: outline, body, edges
    'k': '#0E0A1F', 'g': '#5BF28C',  # the screen, the prompt
}
# The two colours of "wasm" and "kernel", for GitHub's light and dark themes.
NAME = {'light': ('#6A4BFF', '#1B1035'), 'dark': ('#9C86FF', '#FFFFFF')}
SCALE = {'mark': 10, 'logo': 5}  # px for each grid pixel
GAP = 26  # px between the mark and the name

CHIP = 26  # the chip, in pixels
N = CHIP + 22  # the grid: the chip, the gold frame, and 9 pixels of board on each side
WA = ["##..###..##..###..", "##..###..##..###..", ".##.###.##..##.##.", ".##.#.#.##..##.##.",
      ".####.####..##.##.", "..###.###...#####.", "..##...##..##...##", "..##...##..##...##"]
PROMPT = ["##......", ".##.....", "..##....", ".##.....", "##..####"]
g = [['.'] * N for _ in range(N)]


def blit(bitmap, x0, y0, color):
    for y, r in enumerate(bitmap):
        for x, ch in enumerate(r):
            if ch == '#':
                g[y0 + y][x0 + x] = color


def box(a, b, fill, light, dark, line, cut):
    """A square from a to b (inclusive): corners cut, an outline, light top-left and dark bottom-right edges."""
    for y in range(a, b + 1):
        for x in range(a, b + 1):
            d = min(x - a, b - x) + min(y - a, b - y)
            if d < cut:
                continue
            g[y][x] = (line if x in (a, b) or y in (a, b) or d == cut else light if a + 1 in (x, y)
                       else dark if b - 1 in (x, y) else fill)


# the board, with a gold edge, a soft line inside it on the top and left, and the pin-1 triangle
box(0, N - 1, 'S', 'Y', 'D', 'R', 3)
for i in range(3, N - 3):
    for y, x in ((2, i), (i, 2)):
        if g[y][x] == 'S':
            g[y][x] = 'M'
for y in range(3, 6):
    for x in range(3, 9 - y):
        g[y][x] = 'Y'
# four legs a side, centred on the frame, to square pads; the outer legs bend toward the corners
for dx, bend in ((-8, -1), (-3, 0), (3, 0), (8, 1)):
    x0 = N // 2 + dx
    leg = [(x0, 8), (x0 + bend, 7), (x0 + 2 * bend, 6), (x0 + 2 * bend, 5)]
    ex, step = leg[-1][0], 1 if leg[-1][0] < N // 2 else -1
    pads = [(ex, 4), (ex + step, 4), (ex, 3), (ex + step, 3)]
    for points, color in ((leg, 'G'), (pads, 'Y')):
        for x, y in points:
            for px, py in ((x, y), (N - 1 - x, N - 1 - y), (y, N - 1 - x), (N - 1 - y, x)):
                g[py][px] = color
# the gold frame
box(9, 12 + CHIP, 'G', 'Y', 'D', 'U', 1)
# the chip: outline with cut corners and a notch on top, light top-left, dark bottom-right
C, L, m = 11, CHIP - 1, CHIP // 2
for i in range(1, L):
    g[C][C + i] = g[C + L][C + i] = g[C + i][C] = g[C + i][C + L] = 'o'
for y in range(1, L):
    for x in range(1, L):
        g[C + y][C + x] = 'h' if (y == 1 or x == 1) else 's' if (y == L - 1 or x == L - 1) else 'b'
g[C + 1][C + L - 1] = g[C + L - 1][C + 1] = 'b'
g[C][C + m - 1] = g[C][C + m] = 'G'; g[C + 1][C + m - 1] = g[C + 1][C + m] = 'o'
# the WA in light gold with a few gold particles: near-white glints and base gold flecks, at
# fixed places so that the files stay the same from run to run
wx = wy = (CHIP - len(WA[0])) // 2
for y, r in enumerate(WA):
    for x, ch in enumerate(r):
        if ch == '#':
            px, py = C + wx + x, C + wy + y
            h = (px * 73 + py * 151 + px * py * 7) % 23
            g[py][px] = 'q' if h == 0 else 'G' if h == 11 else 'Y'
# the recessed screen: 1 px of purple on each side; the prompt has a black row above and below
top, bot, left, right = wy + len(WA) + 2, L - 3, 3, L - 3
for y in range(top, bot + 1):
    for x in range(left, right + 1):
        g[C + y][C + x] = 's' if (y == top or x == left) else 'h' if (y == bot or x == right) else 'k'
g[C + top][C + right] = g[C + bot][C + left] = 'b'
blit(PROMPT, C + left + 1 + (right - left - 1 - len(PROMPT[0])) // 2, C + top + 2, 'g')
MARK = [''.join(r) for r in g]


def paths(rows):
    """One <path> per colour, made of the runs of that colour in each row."""
    out = []
    for color in sorted(set(''.join(rows)) - {'.'}):
        d = []
        for y, r in enumerate(rows):
            x = 0
            while x < len(r):
                if r[x] == color:
                    x0 = x
                    while x < len(r) and r[x] == color:
                        x += 1
                    d.append('M%d %dh%dv1h-%dz' % (x0, y, x - x0, x - x0))
                else:
                    x += 1
        out.append('<path fill="%s" d="%s"/>' % (PAL[color], ''.join(d)))
    return out


def head(w, h, extra=''):
    return ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 %d %d" width="%d" height="%d"%s '
            'role="img" aria-label="wasmkernel">' % (w, h, w, h, extra), '<title>wasmkernel</title>']


def mark_svg():
    n, s = len(MARK), SCALE['mark']
    out = head(n * s, n * s, ' shape-rendering="crispEdges"')
    out += ['<g transform="scale(%d)">' % s] + paths(MARK) + ['</g>', '</svg>']
    return '\n'.join(out) + '\n'


def logo_svg(theme):
    wm = json.load(open(os.path.join(OUT, 'wordmark.json')))
    s = SCALE['logo']
    mark = len(MARK) * s
    w = max(round(wm['width']), mark) + 8
    h = mark + GAP + round(wm['height'])
    wasm, kernel = NAME[theme]
    out = head(w, h)
    out += ['<g shape-rendering="crispEdges" transform="translate(%d 0) scale(%d)">' % ((w - mark) // 2, s)]
    out += paths(MARK) + ['</g>', '<g transform="translate(%.2f %d)">' % ((w - wm['width']) / 2, mark + GAP)]
    out += ['<path fill="%s" d="%s"/>' % (wasm if i < 4 else kernel, d) for i, d in enumerate(wm['letters'])]
    out += ['</g>', '</svg>']
    return '\n'.join(out) + '\n'


for theme in ('light', 'dark'):
    with open(os.path.join(OUT, 'wasmkernel-logo-%s.svg' % theme), 'w') as f:
        f.write(logo_svg(theme))
with open(os.path.join(OUT, 'wasmkernel-mark.svg'), 'w') as f:
    f.write(mark_svg())
