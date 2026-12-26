#!/usr/bin/env python3
"""Render the 3-panel panoramic Page-1 hero figure for xyx-formulas-on-four-variables.

Designed specifically at 1:1 print scale for hughes-article.cls Page-1 hero stage:
6.30 x 1.60 in (aspect ratio 3.94:1), 300 DPI, >= 8pt print typography.
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np


NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A1E"
GOLD_LIGHT = "#FDF6E7"
SLATE = "#CBD5E1"
SLATE_EDGE = "#475569"
GREEN = "#1E6B45"
TINT = "#DCEAF7"
INK = "#1E293B"
MUTED = "#4A5568"

SPOT = {0: (0.0, 1.0), 1: (1.0, 1.0), 2: (1.0, 0.0), 3: (0.0, 0.0)}


def _draw_mini_digraph(ax, arcs, x0, y0, size, arrow_col, node_col):
    def at(v):
        sx, sy = SPOT[v]
        return x0 + size * sx, y0 + size * sy

    rad = 0.165 * size
    for a, b in sorted(arcs):
        (xa, ya), (xb, yb) = at(a), at(b)
        dx, dy = xb - xa, yb - ya
        d = math.hypot(dx, dy)
        off = 0.068 * size if (b, a) in arcs else 0.0
        nx, ny = -dy / d * off, dx / d * off
        r = rad * 1.12 / d
        arr = patches.FancyArrowPatch(
            (xa + nx + dx * r, ya + ny + dy * r),
            (xb + nx - dx * r, yb + ny - dy * r),
            arrowstyle="-|>",
            mutation_scale=6.2,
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
        ax.text(x, y, "ABCD"[v], ha="center", va="center", fontsize=6.8,
                fontweight="bold", color=INK, zorder=4)


def make_hero(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
        "axes.edgecolor": "#334155",
        "axes.linewidth": 0.7,
        "font.size": 8.0,
    })

    fig = plt.figure(figsize=(6.30, 1.60), dpi=300)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.35, 1.02, 1.23], wspace=0.20,
        left=0.055, right=0.985, top=0.84, bottom=0.21
    )

    # ------------------------------------------------------------------
    # Panel (a): Exact 217-class census by arc count (205 unavoidable / 12 avoidable)
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    ks = np.arange(1, 13)
    unavoid = np.array([1, 5, 13, 27, 38, 48, 38, 27, 7, 1, 0, 0])
    avoid = np.array([0, 0, 0, 0, 0, 0, 0, 0, 6, 4, 1, 1])

    ax1.bar(ks, unavoid, width=0.72, color=SLATE, edgecolor=SLATE_EDGE, lw=0.45,
            label="Unavoidable (205)", zorder=3)
    ax1.bar(ks, avoid, bottom=unavoid, width=0.72, color=NAVY, edgecolor=DARK_NAVY, lw=0.45,
            label="2-avoidable (12)", zorder=3)
    ax1.axvline(8.5, color=GOLD, lw=1.0, ls="--", zorder=4)

    for k, u, a in zip(ks, unavoid, avoid):
        if a > 0:
            ax1.text(k, u + a + 1.5, str(a), ha="center", va="bottom",
                     fontsize=7.6, fontweight="bold", color=NAVY)
    ax1.text(8.85, 48.0, "min = 9\n(6 classes)", ha="left", va="top",
             fontsize=7.3, fontweight="bold", color=NAVY, linespacing=1.15)

    ax1.set_xticks([1, 3, 5, 7, 9, 11, 12])
    ax1.set_yticks([0, 20, 40, 60])
    ax1.set_ylim(0, 66)
    ax1.set_xlim(0.3, 12.7)
    ax1.tick_params(labelsize=7.5, length=2, pad=1.5)
    ax1.grid(axis="y", ls=":", lw=0.45, color="#CBD5E1", zorder=0)
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper left", frameon=False, fontsize=6.9, handlelength=0.9,
               borderpad=0.05, labelspacing=0.14)
    ax1.set_title("(a) 217 classes by fragment count", fontsize=8.3, fontweight="bold",
                  color=INK, pad=6)
    ax1.set_xlabel("Fragments (arcs)", fontsize=7.5, color=MUTED, labelpad=2)
    ax1.set_ylabel("Classes", fontsize=7.5, color=MUTED, labelpad=2)

    # ------------------------------------------------------------------
    # Panel (b): Boundary contrast — S1 (9 arcs, avoidable) vs M1 (10 arcs, longest avoiding word 81)
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.axis("off")
    ax2.set_xlim(-0.22, 2.52)
    ax2.set_ylim(-0.66, 1.38)
    ax2.set_aspect("equal")

    s1_arcs = {(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (2, 3)}
    m1_arcs = {(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3), (2, 0), (2, 1), (3, 0), (3, 1)}

    _draw_mini_digraph(ax2, s1_arcs, x0=0.0, y0=-0.02, size=0.90, arrow_col=NAVY, node_col=TINT)
    _draw_mini_digraph(ax2, m1_arcs, x0=1.38, y0=-0.02, size=0.90, arrow_col=SLATE_EDGE, node_col=GOLD_LIGHT)

    ax2.text(0.45, 1.09, r"$S_1$ (9 arcs)", ha="center", va="bottom",
             fontsize=7.7, fontweight="bold", color=NAVY)
    ax2.text(0.45, -0.25, "1 of 7 minimal\navoidable", ha="center", va="top",
             fontsize=7.0, color=NAVY, linespacing=1.15)

    ax2.text(1.83, 1.09, r"$M_1$ (10 arcs)", ha="center", va="bottom",
             fontsize=7.7, fontweight="bold", color="#8A5A0A")
    ax2.text(1.83, -0.25, "1 of 5 maximal\nunavoidable\n(max len 81)", ha="center", va="top",
             fontsize=7.0, color=MUTED, linespacing=1.15)

    ax2.set_title("(b) Exact boundary antichains", fontsize=8.3, fontweight="bold",
                  color=INK, pad=6)

    # ------------------------------------------------------------------
    # Panel (c): Narayana's word & 3 binary morphic images covering all 7 minimal classes
    # ------------------------------------------------------------------
    ax3 = fig.add_subplot(gs[0, 2])
    ax3.axis("off")
    ax3.set_xlim(0.0, 10.0)
    ax3.set_ylim(0.0, 4.4)

    # Top strip: Narayana prefix 0120010120
    nar = "0120010120"
    col_map = {"0": "#DCEAF7", "1": "#6DA7EC", "2": NAVY}
    txt_map = {"0": INK, "1": INK, "2": "white"}
    ax3.text(0.0, 3.88, "nar:", ha="left", va="center", fontsize=7.6,
             fontweight="bold", color=INK)
    bx0 = 1.65
    cw = 0.72
    for i, ch in enumerate(nar):
        ax3.add_patch(patches.Rectangle(
            (bx0 + i * cw, 3.46), cw - 0.05, 0.80,
            facecolor=col_map[ch], edgecolor="white", lw=0.6
        ))
        ax3.text(bx0 + i * cw + (cw - 0.05) / 2, 3.86, ch, ha="center", va="center",
                 fontsize=7.6, fontweight="bold", color=txt_map[ch], family="DejaVu Sans Mono")
    ax3.text(bx0 + len(nar) * cw + 0.15, 3.86, "...", ha="left", va="center",
             fontsize=8.0, color=MUTED)

    # Three morphic cover rows
    rows = [
        (2.42, r"$\alpha$", "0 / 11 / 01", r"$S_1, G_2, G_3, G_4, G_6$", NAVY, "#EDF3F7"),
        (1.32, r"$\beta$", "01 / 0 / 0110", r"$G_4, G_5, G_6$", "#8A5A0A", GOLD_LIGHT),
        (0.22, r"$\gamma$", "001 / 1001 / 101", r"$S_1, G_6, S_{10}$", GREEN, "#EAF5EF"),
    ]
    for y, sym, rule, cov, col, bg in rows:
        ax3.add_patch(patches.FancyBboxPatch(
            (0.05, y), 9.85, 0.86, boxstyle="round,pad=0.04,rounding_size=0.14",
            facecolor=bg, edgecolor=col, lw=0.65
        ))
        ax3.text(0.45, y + 0.43, sym, ha="center", va="center", fontsize=8.3,
                 fontweight="bold", color=col)
        ax3.text(1.00, y + 0.43, rule, ha="left", va="center", fontsize=7.0,
                 color=INK, family="DejaVu Sans Mono")
        ax3.text(9.68, y + 0.43, cov, ha="right", va="center", fontsize=7.3,
                 fontweight="bold", color=col)

    ax3.set_title("(c) 3 Narayana images cover all 7", fontsize=8.3, fontweight="bold",
                  color=INK, pad=6)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Wrote {out_path} (6.30x1.60 in, 300 DPI, ratio=3.94:1)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o", "--output", type=Path,
        default=Path(__file__).resolve().parent / "hero_xyx_formulas_on_four_variables.png",
        help="output PNG path",
    )
    args = parser.parse_args()
    make_hero(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
