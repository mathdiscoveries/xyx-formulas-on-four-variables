#!/usr/bin/env python3
"""Render all 7 minimal 2-avoidable and 5 maximal unavoidable 4-vertex digraphs (300 DPI)."""

from __future__ import annotations

import argparse
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches


NAVY = "#1B4F72"
TINT = "#DCEAF7"
GOLD_EDGE = "#8A5A0A"
GOLD_BG = "#FDF6E7"
SLATE_EDGE = "#475569"
INK = "#1E293B"
MUTED = "#4A5568"

SPOT = {0: (0.0, 1.0), 1: (1.0, 1.0), 2: (1.0, 0.0), 3: (0.0, 0.0)}

MINIMAL = [
    ("S1", "01 02 03 10 12 13 20 21 23", r"$\alpha, \gamma, w$"),
    ("G2", "01 02 03 10 12 13 20 21 32", r"$\alpha(\mathrm{nar})$"),
    ("G3", "01 02 03 10 12 13 20 23 30", r"$\alpha(\mathrm{nar})$"),
    ("G4", "01 02 03 10 12 20 21 31 32", r"$\alpha, \beta$"),
    ("G5", "01 02 03 10 12 20 23 30 31", r"$\beta(\mathrm{nar})$"),
    ("G6", "01 02 03 12 13 21 23 31 32", r"$\alpha, \beta, \gamma$"),
    ("S10", "01 02 03 10 12 13 20 23 31 32", r"$\gamma, w$"),
]

MAXIMAL = [
    ("M1", "01 02 03 10 12 13 20 21 30 31", "max len 81\n(62,118 tested)"),
    ("M2", "01 02 03 10 12 13 20 23 31", "max len 88\n(122,990 tested)"),
    ("M3", "01 02 03 10 12 13 20 23 32", "max len 101\n(727,866 tested)"),
    ("M4", "01 02 03 10 12 20 23 31 32", "max len 164\n(645,746 tested)"),
    ("M5", "01 02 03 10 12 21 23 31 32", "max len 163\n(636,758 tested)"),
]


def _parse(spec: str):
    return frozenset((int(t[0]), int(t[1])) for t in spec.split())


def _draw_digraph(ax, arcs, x0, y0, size, arrow_col, node_col):
    def at(v):
        sx, sy = SPOT[v]
        return x0 + size * sx, y0 + size * sy

    rad = 0.16 * size
    for a, b in sorted(arcs):
        (xa, ya), (xb, yb) = at(a), at(b)
        dx, dy = xb - xa, yb - ya
        d = math.hypot(dx, dy)
        off = 0.062 * size if (b, a) in arcs else 0.0
        nx, ny = -dy / d * off, dx / d * off
        r = rad * 1.12 / d
        arr = patches.FancyArrowPatch(
            (xa + nx + dx * r, ya + ny + dy * r),
            (xb + nx - dx * r, yb + ny - dy * r),
            arrowstyle="-|>",
            mutation_scale=6.8,
            color=arrow_col,
            lw=0.85,
            shrinkA=0,
            shrinkB=0,
            zorder=2,
        )
        ax.add_patch(arr)
    for v in range(4):
        x, y = at(v)
        ax.add_patch(
            patches.Circle((x, y), rad, facecolor=node_col, edgecolor=INK, lw=0.65, zorder=3)
        )
        ax.text(x, y, "ABCD"[v], ha="center", va="center", fontsize=7.0,
                fontweight="bold", color=INK, zorder=4)


def make_fig(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    })
    fig, (top, bot) = plt.subplots(2, 1, figsize=(6.80, 3.45), dpi=300)
    for ax in (top, bot):
        ax.set_aspect("equal")
        ax.axis("off")

    step = 1.48
    for k, (name, spec, wit) in enumerate(MINIMAL):
        arcs = _parse(spec)
        x0 = k * step
        _draw_digraph(top, arcs, x0=x0, y0=0.0, size=0.95, arrow_col=NAVY, node_col=TINT)
        label = rf"${name[0]}_{{{name[1:]}}}$ ({len(arcs)})"
        top.text(x0 + 0.475, 1.24, label, ha="center", va="bottom",
                 fontsize=8.0, fontweight="bold", color=NAVY)
        top.text(x0 + 0.475, -0.26, wit, ha="center", va="top",
                 fontsize=7.3, color=INK)

    top.set_xlim(-0.32, 6 * step + 1.28)
    top.set_ylim(-0.82, 1.85)
    top.text(-0.30, 1.66,
             "(a) Seven minimal 2-avoidable digraphs (arc count) and proved avoiding binary words",
             ha="left", va="bottom", fontsize=8.4, fontweight="bold", color=INK)

    for k, (name, spec, info) in enumerate(MAXIMAL):
        arcs = _parse(spec)
        x0 = (k + 1) * step
        _draw_digraph(bot, arcs, x0=x0, y0=0.0, size=0.95, arrow_col=SLATE_EDGE, node_col=GOLD_BG)
        label = rf"${name[0]}_{{{name[1:]}}}$ ({len(arcs)})"
        bot.text(x0 + 0.475, 1.24, label, ha="center", va="bottom",
                 fontsize=8.0, fontweight="bold", color=GOLD_EDGE)
        bot.text(x0 + 0.475, -0.26, info, ha="center", va="top",
                 fontsize=6.9, color=MUTED, linespacing=1.18)

    bot.set_xlim(-0.32, 6 * step + 1.28)
    bot.set_ylim(-0.82, 1.85)
    bot.text(-0.30, 1.66,
             "(b) Five maximal unavoidable digraphs (arc count), max avoiding length, and exhaustive tree size",
             ha="left", va="bottom", fontsize=8.4, fontweight="bold", color=INK)

    plt.subplots_adjust(hspace=0.22, left=0.01, right=0.99, top=0.96, bottom=0.03)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(f"Wrote {out_path} (300 DPI)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o", "--output", type=Path,
        default=Path(__file__).resolve().parent / "boundary_digraphs.png",
        help="output PNG path",
    )
    args = parser.parse_args()
    make_fig(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
