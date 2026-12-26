#!/usr/bin/env python3
"""Render exhaustive death-tree profiles (M1..M5 + joint 7) and compatibility clique cover (300 DPI)."""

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
TEAL = "#1B7A6C"
GOLD = "#C88A1E"
RED = "#A62626"
SLATE = "#64748B"
INK = "#1E293B"
MUTED = "#4A5568"

# Exact counts by length from maximal5.log (verified against M1 and joint-7 replays in recompute.py)
M1_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 112, 144, 174, 228, 270, 336, 364, 394, 398, 424, 428, 440, 466, 492, 522, 568, 592, 612, 636, 640, 606, 620, 598, 588, 588, 588, 608, 632, 664, 672, 712, 752, 708, 696, 664, 588, 536, 496, 444, 444, 464, 420, 416, 408, 412, 420, 416, 392, 392, 424, 416, 436, 436, 448, 480, 484, 480, 480, 496, 388, 308, 244, 220, 220, 188, 148, 104, 80, 76, 52, 24, 8]
M2_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 170, 240, 328, 420, 508, 584, 662, 706, 774, 824, 856, 920, 938, 964, 994, 1060, 1082, 1170, 1184, 1210, 1226, 1274, 1268, 1304, 1336, 1364, 1428, 1444, 1464, 1464, 1472, 1480, 1530, 1552, 1496, 1456, 1368, 1280, 1198, 1140, 1084, 1052, 1048, 1064, 1032, 1052, 1052, 1036, 1032, 884, 780, 708, 600, 512, 468, 412, 356, 340, 312, 300, 304, 288, 288, 280, 264, 276, 292, 188, 148, 136, 108, 96, 76, 64, 40, 20, 8, 4]
M3_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 174, 252, 360, 494, 636, 804, 1002, 1182, 1426, 1662, 1950, 2212, 2520, 2788, 3122, 3492, 3814, 4166, 4516, 4790, 5090, 5362, 5620, 5900, 6306, 6568, 6738, 6936, 6988, 7104, 7238, 7456, 7632, 7908, 7878, 7928, 7950, 7880, 7836, 7844, 7708, 7560, 7420, 7264, 7136, 7052, 6912, 6828, 6808, 6592, 6360, 6104, 5896, 5744, 5628, 5308, 5076, 4932, 4656, 4412, 4256, 4032, 3960, 3912, 3764, 3556, 3404, 3244, 3112, 2948, 2748, 2620, 2460, 2216, 2000, 1812, 1392, 1184, 992, 800, 644, 500, 364, 256, 188, 124, 84, 52, 16, 12, 8]
M4_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 170, 240, 332, 430, 536, 644, 762, 854, 970, 1066, 1164, 1264, 1338, 1454, 1562, 1700, 1772, 1892, 1960, 2034, 2122, 2196, 2236, 2258, 2296, 2322, 2386, 2422, 2470, 2502, 2504, 2544, 2624, 2680, 2668, 2618, 2560, 2566, 2546, 2524, 2526, 2476, 2430, 2496, 2568, 2636, 2628, 2576, 2560, 2472, 2432, 2472, 2412, 2328, 2316, 2300, 2296, 2308, 2252, 2244, 2332, 2392, 2448, 2528, 2544, 2584, 2688, 2592, 2568, 2576, 2528, 2532, 2548, 2560, 2644, 2696, 2728, 2796, 2784, 2764, 2816, 2808, 2764, 2764, 2724, 2772, 2868, 2924, 2952, 2956, 2908, 2888, 2908, 2828, 2796, 2744, 2680, 2668, 2648, 2640, 2692, 2704, 2720, 2772, 2756, 2792, 2860, 2916, 2900, 2928, 2928, 2996, 2892, 2844, 2836, 2808, 2752, 2752, 2760, 2684, 2688, 2660, 2632, 2632, 2572, 2504, 2512, 2260, 2088, 1968, 1740, 1600, 1496, 1368, 1220, 1060, 892, 800, 720, 632, 556, 440, 320, 276, 224, 180, 152, 96, 48, 36, 20, 16, 12, 4]
M5_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 118, 170, 240, 332, 428, 536, 644, 758, 850, 958, 1060, 1158, 1256, 1332, 1452, 1566, 1712, 1808, 1938, 2024, 2110, 2210, 2316, 2396, 2454, 2512, 2542, 2648, 2720, 2796, 2822, 2828, 2878, 2964, 3040, 3024, 3004, 2928, 2878, 2830, 2816, 2786, 2756, 2742, 2808, 2900, 2976, 2968, 2924, 2896, 2768, 2776, 2800, 2664, 2504, 2400, 2324, 2304, 2260, 2136, 2116, 2152, 2232, 2300, 2368, 2368, 2428, 2520, 2436, 2408, 2372, 2344, 2368, 2408, 2416, 2456, 2460, 2548, 2624, 2612, 2572, 2580, 2576, 2572, 2560, 2504, 2540, 2624, 2720, 2776, 2756, 2708, 2712, 2740, 2672, 2604, 2520, 2480, 2492, 2492, 2484, 2476, 2460, 2516, 2572, 2556, 2572, 2624, 2696, 2716, 2728, 2712, 2756, 2668, 2668, 2672, 2608, 2564, 2588, 2620, 2548, 2500, 2444, 2452, 2464, 2412, 2352, 2300, 2048, 1936, 1824, 1596, 1460, 1360, 1268, 1144, 972, 824, 736, 664, 592, 512, 384, 292, 252, 208, 164, 128, 68, 40, 28, 16, 12, 4]
JOINT_COUNTS = [2, 4, 6, 10, 16, 24, 36, 56, 80, 112, 154, 196, 250, 294, 330, 322, 324, 308, 318, 328, 330, 324, 316, 286, 284, 282, 302, 308, 308, 286, 278, 250, 234, 216, 222, 232, 236, 236, 218, 196, 170, 132, 108, 88, 66, 44, 30, 20, 10, 4]


def make_fig(out_path: Path) -> None:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["Helvetica", "DejaVu Sans", "Arial"],
        "axes.edgecolor": "#334155",
        "axes.linewidth": 0.7,
    })

    fig = plt.figure(figsize=(6.80, 2.75), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.28, 1.0], wspace=0.22,
                          left=0.08, right=0.985, top=0.88, bottom=0.17)

    # ------------------------------------------------------------------
    # Panel (a): Avoiding-word profiles by length for M1..M5 and Joint-7
    # ------------------------------------------------------------------
    ax1 = fig.add_subplot(gs[0, 0])
    series = [
        (M3_COUNTS, r"$M_3$ (max 101)", NAVY, "-", 1.45),
        (M4_COUNTS, r"$M_4$ (max 164)", TEAL, "-", 1.35),
        (M5_COUNTS, r"$M_5$ (max 163)", "#5E81AC", "--", 1.15),
        (M2_COUNTS, r"$M_2$ (max 88)", GOLD, "-", 1.25),
        (M1_COUNTS, r"$M_1$ (max 81)", "#8B5A2B", "-", 1.20),
        (JOINT_COUNTS, "Joint 7 (max 50)", RED, "-", 1.45),
    ]
    for arr, label, col, ls, lw in series:
        xs = np.arange(1, len(arr) + 2)
        ys = np.array(arr + [0])
        ax1.plot(xs, ys, label=label, color=col, ls=ls, lw=lw)

    ax1.set_xlim(0, 172)
    ax1.set_ylim(-250, 8600)
    ax1.set_xlabel("Binary word length $n$", fontsize=8.0, color=INK)
    ax1.set_ylabel("Avoiding binary words", fontsize=8.0, color=INK)
    ax1.tick_params(labelsize=7.5)
    ax1.grid(ls=":", lw=0.45, color="#CBD5E1")
    ax1.spines["top"].set_visible(False)
    ax1.spines["right"].set_visible(False)
    ax1.legend(loc="upper right", frameon=True, facecolor="white", edgecolor="#E2E8F0",
               fontsize=6.9, ncol=1, handlelength=1.4, borderpad=0.35, labelspacing=0.25)
    ax1.set_title("(a) Exhaustive avoiding-word profiles", fontsize=8.5, fontweight="bold",
                  color=INK, pad=5)

    # ------------------------------------------------------------------
    # Panel (b): Compatibility graph & 3 maximal cliques (alpha, beta, gamma)
    # ------------------------------------------------------------------
    ax2 = fig.add_subplot(gs[0, 1])
    ax2.axis("off")
    ax2.set_xlim(-1.82, 1.82)
    ax2.set_ylim(-1.44, 1.38)
    ax2.set_aspect("equal")

    # Hand-tuned clean positions separating the 3 cliques clearly:
    # alpha = {S1, G2, G3, G4, G6}, beta = {G4, G5, G6}, gamma = {S1, G6, S10}
    pos = {
        "G6": (0.00, 0.05),
        "S1": (-0.65, 0.72),
        "G2": (-1.10, -0.05),
        "G3": (-0.62, -0.82),
        "G4": (0.48, -0.78),
        "G5": (1.16, -0.35),
        "S10": (0.55, 0.92),
    }

    # Soft clique polygons
    def draw_hull(nodes, fc, ec, pad=0.22):
        pts = np.array([pos[n] for n in nodes])
        cx, cy = pts.mean(axis=0)
        angles = np.arctan2(pts[:, 1] - cy, pts[:, 0] - cx)
        order = np.argsort(angles)
        pts = pts[order]
        # Expand slightly from centroid
        vecs = pts - np.array([cx, cy])
        norms = np.linalg.norm(vecs, axis=1, keepdims=True)
        norms = np.where(norms == 0, 1.0, norms)
        expanded = pts + vecs / norms * pad
        poly = patches.Polygon(expanded, closed=True, facecolor=fc, edgecolor=ec,
                               lw=0.95, alpha=0.28, zorder=1)
        ax2.add_patch(poly)

    draw_hull(["S1", "G2", "G3", "G4", "G6"], "#6DA7EC", NAVY, pad=0.24)
    draw_hull(["G4", "G5", "G6"], "#F5D08A", GOLD, pad=0.23)
    draw_hull(["S1", "G6", "S10"], "#7CC5A2", TEAL, pad=0.23)

    incompat = {
        ("S1", "G5"): 50,
        ("G2", "G5"): 50,
        ("G3", "G5"): 54,
        ("G5", "S10"): 72,
        ("G3", "S10"): 152,
        ("G4", "S10"): 163,
        ("G2", "S10"): 164,
    }
    names = list(pos.keys())
    # Draw compatible edges (light solid)
    for i, a in enumerate(names):
        for b in names[i + 1 :]:
            if (a, b) not in incompat and (b, a) not in incompat:
                xa, ya = pos[a]
                xb, yb = pos[b]
                ax2.plot([xa, xb], [ya, yb], color="#94A3B8", lw=0.75, zorder=2)

    # Draw incompatible edges (dashed red)
    for (a, b), dlen in incompat.items():
        xa, ya = pos[a]
        xb, yb = pos[b]
        ax2.plot([xa, xb], [ya, yb], color=RED, lw=0.95, ls="--", alpha=0.82, zorder=2.5)

    # Draw vertices
    for n, (x, y) in pos.items():
        ax2.add_patch(patches.Circle((x, y), 0.19, facecolor="white", edgecolor=INK, lw=0.95, zorder=4))
        lab = rf"${n[0]}_{{{n[1:]}}}$"
        ax2.text(x, y, lab, ha="center", va="center", fontsize=7.6, fontweight="bold", color=INK, zorder=5)

    # Clique labels cleanly outside nodes
    ax2.text(-1.38, 0.72, r"$\alpha(\mathrm{nar})$" + "\n(5 classes)", ha="center", va="center",
             fontsize=7.2, fontweight="bold", color=NAVY, linespacing=1.12)
    ax2.text(1.26, -1.04, r"$\beta(\mathrm{nar})$" + "\n(3 classes)", ha="center", va="center",
             fontsize=7.2, fontweight="bold", color="#8A5A0A", linespacing=1.12)
    ax2.text(1.26, 0.96, r"$\gamma(\mathrm{nar})$" + "\n(3 classes)", ha="center", va="center",
             fontsize=7.2, fontweight="bold", color=TEAL, linespacing=1.12)

    # Compact legend at bottom
    ax2.plot([-1.45, -1.18], [-1.32, -1.32], color="#94A3B8", lw=1.0)
    ax2.text(-1.12, -1.32, "14 compatible pairs", ha="left", va="center", fontsize=6.9, color=MUTED)
    ax2.plot([0.20, 0.47], [-1.32, -1.32], color=RED, lw=1.0, ls="--")
    ax2.text(0.53, -1.32, "7 incompatible", ha="left", va="center", fontsize=6.9, color=RED)

    ax2.set_title("(b) Compatibility cliques (min cover = 3)", fontsize=8.5, fontweight="bold",
                  color=INK, pad=5)

    out_path.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(out_path, dpi=300)
    plt.close(fig)
    print(f"Wrote {out_path} (300 DPI)")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "-o", "--output", type=Path,
        default=Path(__file__).resolve().parent / "trees_and_narayana.png",
        help="output PNG path",
    )
    args = parser.parse_args()
    make_fig(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
