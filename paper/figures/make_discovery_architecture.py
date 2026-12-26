#!/usr/bin/env python3
"""Render Section 1 Discovery & Proof Architecture schematic (300 DPI) for Draft 4."""

from __future__ import annotations

import argparse
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches


NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#C88A1E"
GOLD_BG = "#FDF6E7"
GREEN = "#1E6B45"
GREEN_BG = "#EAF5EF"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#94A3B8"
SLATE_EDGE = "#475569"
INK = "#1E293B"
MUTED = "#4A5568"


def _box(ax, x, y, w, h, title, lines, edge, fill, title_col):
    ax.add_patch(patches.FancyBboxPatch(
        (x, y), w, h, boxstyle="round,pad=0.04,rounding_size=0.12",
        facecolor=fill, edgecolor=edge, lw=0.90, zorder=2
    ))
    ax.text(x + 0.14, y + h - 0.18, title, ha="left", va="top",
            fontsize=7.3, fontweight="bold", color=title_col, zorder=3)
    ax.text(x + 0.14, y + h - 0.48, "\n".join(lines), ha="left", va="top",
            fontsize=6.6, color=INK, linespacing=1.28, zorder=3)


def make_fig(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
    })
    fig, ax = plt.subplots(figsize=(7.00, 3.55), dpi=300)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 6.25)
    ax.axis("off")

    headers = [
        (0.15, 3.90, "I. WHAT WAS FOUND", NAVY),
        (4.35, 3.90, "II. HOW IT WAS PROVED", DARK_NAVY),
        (8.55, 3.90, "III. PURE-KERNEL VERIFICATION", GREEN),
    ]
    for x, w, label, col in headers:
        ax.add_patch(patches.Rectangle((x, 5.78), w, 0.36, facecolor=col, edgecolor="none", zorder=2))
        ax.text(x + w / 2, 5.96, label, ha="center", va="center",
                fontsize=7.5, fontweight="bold", color="white", zorder=3)

    # Column I
    _box(ax, 0.15, 2.98, 3.90, 2.62,
         "4-Variable Classification",
         [
             "• 4,096 labelled loopless digraphs on",
             "  4 vertices form 218 classes, 217 of",
             "  them non-empty (one is empty).",
             "• Exact split of the 217: 12 are",
             "  2-avoidable, 205 unavoidable.",
             "• Min fragments = 9 (6 classes);",
             "  all 197 with <= 8 arcs unavoidable.",
             "• 7 minimal avoidable (6×9, 1×10)",
             "  and 5 maximal unavoidable (1×10,",
             "  4×9), counted by arcs.",
         ],
         NAVY, TINT, NAVY)

    _box(ax, 0.15, 0.78, 3.90, 2.02,
         "Narayana Cover & Compatibility",
         [
             "• 3 binary images of Narayana's",
             "  word nar (0->01, 1->2, 2->0)",
             "  cover all 7 minimal classes:",
             "  α (5), β (3), γ (3).",
             "• 14 compatible vs. 7 incompatible",
             "  pairs; 3 binary words minimal.",
         ],
         NAVY, "white", NAVY)

    # Column II
    _box(ax, 4.35, 4.02, 3.90, 1.58,
         "Stage 1: Orbit Census & Antichains",
         [
             "• 4,096 masks -> 218 orbits",
             "  -> 217 non-empty orbits.",
             "• Of the 217: 12 lie above min7,",
             "  205 below max5, none both.",
         ],
         DARK_NAVY, "white", DARK_NAVY)

    _box(ax, 4.35, 2.38, 3.90, 1.46,
         "Stage 2: Factor-Learning DAGs",
         [
             "• Two-sided DeadAny DAGs refute",
             "  M1..M5 and all 7 incompatible",
             "  minimal pairs inside Lean 4.",
         ],
         DARK_NAVY, "white", DARK_NAVY)

    _box(ax, 4.35, 0.78, 3.90, 1.42,
         "Stage 3: Shared Narayana Descent",
         [
             "• 57-shard shared Narayana table +",
             "  level-0 bridges certify all 11",
             "  Narayana pairs (plus w on S1, S10).",
         ],
         DARK_NAVY, "white", DARK_NAVY)

    for y_arr in (3.99, 2.35):
        ax.annotate("", xy=(6.30, y_arr - 0.14), xytext=(6.30, y_arr),
                    arrowprops=dict(arrowstyle="-|>", color=DARK_NAVY, lw=0.95))

    # Column III
    _box(ax, 8.55, 3.48, 3.90, 2.12,
         "Pure-Kernel Lean 4 (8 of 8 Proved)",
         [
             "• XYXAvoid.FourVariables:",
             "  199 local dependencies, 626",
             "  theorems in its axiom audit.",
             "• 0 sorry, 0 native_decide,",
             "  standard 3 axioms only.",
             "• 8/8 main & 6/6 abstract",
             "  proved claims unconditional.",
         ],
         GREEN, GREEN_BG, GREEN)

    _box(ax, 8.55, 0.78, 3.90, 2.52,
         "External Diagnostics & Open Conj.",
         [
             "• 3 tree codes: M1..M5 max lengths",
             "  81..164 (bound 165); joint-7 len 50.",
             "• At least 2 descent provers settle each",
             "  minimal class (772..316k states).",
             "• compute.py replays census, M1,",
             "  joint-7 tree & 250-bit scans.",
         ],
         SLATE_EDGE, PANEL, DARK_NAVY)

    for y_mid in (4.80, 3.12, 1.50):
        ax.annotate("", xy=(4.31, y_mid), xytext=(4.09, y_mid),
                    arrowprops=dict(arrowstyle="-|>", color=RULE, lw=0.95))
    for y_mid in (4.54, 2.04):
        ax.annotate("", xy=(8.51, y_mid), xytext=(8.29, y_mid),
                    arrowprops=dict(arrowstyle="-|>", color=RULE, lw=0.95))

    ax.plot([0.15, 12.45], [0.56, 0.56], color=RULE, lw=0.7)
    ax.text(0.18, 0.28,
            "Unsettled (excluded from proved denominator): Conjecture 9 — polynomial growth and factor-set rigidity of binary words avoiding F_G3.",
            ha="left", va="center", fontsize=6.7, color=MUTED, style="italic")

    plt.tight_layout(pad=0.12)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300, bbox_inches="tight", facecolor="white")
    plt.close(fig)
    print(f"Wrote {out_path} (300 DPI)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o", "--output", type=Path,
        default=Path(__file__).resolve().parent / "discovery_architecture.png",
        help="output PNG path",
    )
    args = parser.parse_args()
    make_fig(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
