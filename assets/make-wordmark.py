#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (C) 2026 unkernel contributors
"""Turns the name "wasmkernel" into outlines and writes them to wordmark.json for make-logo.py.

The name is set in Inter 4.1 Bold (SIL OFL 1.1, https://github.com/rsms/inter) as outlines, so the
logo looks the same on every machine and needs no font. Run it again only to change the name's type:
pip install fonttools, then python3 assets/make-wordmark.py path/to/Inter-Bold.ttf.
"""
import json, os, sys

from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from fontTools.ttLib import TTFont

TEXT, SIZE, TRACKING = 'wasmkernel', 64, -0.035  # px, and the letter spacing in em


def num(v):
    return ('%.2f' % v).rstrip('0').rstrip('.')


font = TTFont(sys.argv[1])
cmap, glyphs, hmtx = font.getBestCmap(), font.getGlyphSet(), font['hmtx']
s = SIZE / font['head'].unitsPerEm
x, letters = 0.0, []
for ch in TEXT:
    g = cmap[ord(ch)]
    pen = SVGPathPen(glyphs, ntos=num)
    # The font's y goes up and SVG's goes down; the baseline is at 0.78 of the size.
    glyphs[g].draw(TransformPen(pen, (s, 0, 0, -s, x, SIZE * 0.78)))
    letters.append(pen.getCommands())
    x += hmtx[g][0] * s + TRACKING * SIZE
name = font['name'].getDebugName(4)
out = {'font': name, 'size': SIZE, 'tracking': TRACKING, 'width': round(x - TRACKING * SIZE, 2),
       'height': round(SIZE * 0.98, 2), 'letters': letters}
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'wordmark.json'), 'w') as f:
    json.dump(out, f, indent=1)
    f.write('\n')
print('wordmark.json: %s, %d letters, %.2f px wide' % (name, len(letters), out['width']))
