"""Generate STIX publication figures for Mission #14."""
import json
import math
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import matplotlib.patches as patches
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 10,
    "axes.titlesize": 10.5,
    "axes.labelsize": 10,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "legend.fontsize": 8.5,
    "axes.linewidth": 0.8,
})

CERT_DIR = Path("certificates")
OUT_DIR = Path("figures")
OUT_DIR.mkdir(exist_ok=True)


def octagon_verts(alpha: float):
    # {max(|x|,|y|) <= 1, |x|+|y| <= alpha}
    c = alpha - 1.0
    return np.array([
        [1.0, c], [c, 1.0], [-c, 1.0], [-1.0, c],
        [-1.0, -c], [-c, -1.0], [c, -1.0], [1.0, -c], [1.0, c]
    ])


def make_fig1():
    cert = json.loads((CERT_DIR / "cert_P8_record_m12L6.json").read_text())
    m, L, N = cert["m"], cert["L"], cert["N"]
    H = N // 2 + 1
    c0 = cert["c0_num"] / 1e6

    # Reconstruct full grid on [-3, 3]^2 for plotting dual weights near P8
    grid_h = np.zeros((H, H))
    grid_h[0, 0] = c0
    for a, b, v in cert["weights"]:
        grid_h[a, b] = v / 1e6
        grid_h[b, a] = v / 1e6

    # Compute exact DFT on [0..H-1]^2 via separable cosine transform
    w = np.array([1.0 if (u == 0 or 2 * u == N) else 2.0 for u in range(H)])
    u = np.arange(H)
    C = np.cos(2.0 * np.pi * np.outer(u, u) / N)  # C[p, a]
    Wgrid = (w[:, None] * w[None, :]) * grid_h
    dft = C @ Wgrid @ C.T  # shape (H, H)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.45), dpi=300)
    fig.subplots_adjust(wspace=0.25, left=0.07, right=0.91, top=0.89, bottom=0.14)

    # Panel (a): Pell-aligned octagon geometry + active dual weights on [-2.1, 2.1]^2
    v_p8 = octagon_verts(math.sqrt(2.0))
    v_hull5 = octagon_verts(8.0 / 5.0)
    v_hull12 = octagon_verts(17.0 / 12.0)

    ax1.fill(v_p8[:, 0], v_p8[:, 1], color="#e8eef7", alpha=0.85, zorder=1, label=r"$P_8$ (open body)")
    ax1.plot(v_hull5[:, 0], v_hull5[:, 1], "--", color="#c0392b", lw=1.25, zorder=2,
             label=r"$m=5$ outer hull $P_8(8/5)$ (blocked)")
    ax1.plot(v_hull12[:, 0], v_hull12[:, 1], "-", color="#1f4e79", lw=1.4, zorder=3,
             label=r"Pell $m=12$ hull $P_8(17/12)$")

    # Scatter nonzero dual weights in [-2.0, 2.0]^2
    xs, ys, vals = [], [], []
    lim = int(2.0 * m)
    for ix in range(-lim, lim + 1):
        for iy in range(-lim, lim + 1):
            a, b = abs(ix) % N, abs(iy) % N
            a = min(a, N - a)
            b = min(b, N - b)
            val = grid_h[a, b]
            if abs(val) > 0.015 and not (ix == 0 and iy == 0):
                xs.append(ix / m)
                ys.append(iy / m)
                vals.append(val)
    xs, ys, vals = np.array(xs), np.array(ys), np.array(vals)
    pos = vals > 0
    neg = vals < 0
    ax1.scatter(xs[pos], ys[pos], s=np.clip(45 * vals[pos], 6, 48), color="#d95f02",
                alpha=0.82, edgecolors="none", zorder=4, label=r"Dual weights $c(x) > 0$")
    ax1.scatter(xs[neg], ys[neg], s=np.clip(45 * (-vals[neg]), 6, 48), color="#2b6cb0",
                alpha=0.82, edgecolors="none", zorder=4, label=r"Dual weights $c(x) < 0$")
    ax1.scatter([0], [0], s=55, color="#111111", marker="*", zorder=6, label=r"Origin $c(0)=1$")

    ax1.set_xlim(-2.05, 2.05)
    ax1.set_ylim(-2.05, 2.48)
    ax1.set_aspect("equal")
    ax1.set_xlabel(r"$x_1$")
    ax1.set_ylabel(r"$x_2$")
    ax1.set_title(r"(a) Pell-Aligned Mesh $\frac{1}{12}\mathbb{Z}^2$ and Dual Support on $P_8$")
    ax1.grid(True, ls=":", lw=0.45, alpha=0.5)
    ax1.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.95, fontsize=7.0,
               columnspacing=0.9, handletextpad=0.4, borderpad=0.32)

    # Panel (b): Certified nonnegative DFT log10(c_hat(p, q) + 1e-3) on fundamental domain
    img = np.log10(np.maximum(dft, 0.0) + 1e-3)
    im = ax2.imshow(img, origin="lower", extent=[-0.5, H - 0.5, -0.5, H - 0.5], cmap="viridis", aspect="equal")
    pos_modes = np.argwhere(dft > 1e-2)
    cbar = fig.colorbar(im, ax=ax2, fraction=0.046, pad=0.04)
    cbar.set_label(r"$\log_{10}(\widehat{c}(p,q) + 10^{-3})$")
    ax2.set_xlabel(r"Dual frequency $p \in \{0,\dots,36\}$")
    ax2.set_ylabel(r"Dual frequency $q \in \{0,\dots,36\}$")
    ax2.set_title(rf"(b) Certified Nonnegative DFT $\widehat{{c}}(p,q) \geq 0$ ({len(pos_modes)} active modes)")

    fig.savefig(OUT_DIR / "fig1_turan_poisson_geometry.pdf")
    fig.savefig(OUT_DIR / "fig1_turan_poisson_geometry.png", dpi=200)
    plt.close(fig)


def make_fig2():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.25), dpi=300)
    fig.subplots_adjust(wspace=0.30, left=0.08, right=0.97, top=0.88, bottom=0.15)

    # Panel (a): Normalized remaining gap (UB - vol/2) / (Delta - vol/2) vs mesh parameter m
    vol_p8 = 2.0 * (math.sqrt(2.0) - 1.0)
    del_p8 = math.sqrt(2.0) - 0.5
    gap_p8 = del_p8 - vol_p8

    vol_b13 = 1.0 / 6.0
    del_b13 = 19.0 / 108.0
    gap_b13 = del_b13 - vol_b13

    # P8 curves: L=4 and L=6
    m_p8_L4 = [5, 7, 12]
    ub_p8_L4 = [0.97208142, 0.88653264, 0.871115]
    rem_p8_L4 = [100.0 * (u - vol_p8) / gap_p8 for u in ub_p8_L4]

    # B1^3 curves: L=2 and L=3
    m_b13_L2 = [4, 6, 8, 10, 12, 14]
    ub_b13_L2 = [0.18750000, 0.18069196, 0.17655346, 0.174835, 0.173766, 0.173120]
    rem_b13_L2 = [100.0 * (u - vol_b13) / gap_b13 for u in ub_b13_L2]

    m_b13_L3 = [8, 10, 12]
    ub_b13_L3 = [0.172770, 0.17099525, 0.16993386]
    rem_b13_L3 = [100.0 * (u - vol_b13) / gap_b13 for u in ub_b13_L3]

    ax1.axhline(100.0, color="#c0392b", ls="--", lw=1.25, label=r"Optimal lattice packing $\Delta(\Omega)$ (100%)")
    ax1.axhline(0.0, color="#2c3e50", ls=":", lw=1.0, label=r"Volume lower bound $\mathrm{vol}(\Omega/2)$ (0%)")
    ax1.plot(m_p8_L4, rem_p8_L4, "o-", color="#1f77b4", lw=1.5, ms=5.5, label=r"$P_8$, $L=4$ ($m=5$ obstructed)")
    ax1.plot([12], [100.0 * (0.84584993 - vol_p8) / gap_p8], "s", color="#0b3c6d", ms=8, zorder=6,
             label=r"$P_8$ certified record ($m=12, L=6$: 20.3%)")
    ax1.plot(m_b13_L2, rem_b13_L2, "^--", color="#2ca02c", lw=1.35, ms=5.5, label=r"$B_1^3$, $L=2$")
    ax1.plot(m_b13_L3, rem_b13_L3, "D-", color="#0f7b3e", lw=1.6, ms=6, label=r"$B_1^3$, $L=3$ (record: 35.3%)")

    # Annotate m=5 barrier cleanly below-left of the green curve
    ax1.annotate(r"$m=5$ barrier" + "\n" + r"($\geq 23/25$)", xy=(5, rem_p8_L4[0]), xytext=(3.8, 122),
                 fontsize=7.8, color="#922b21",
                 arrowprops=dict(arrowstyle="->", color="#922b21", lw=0.85))

    ax1.set_xlim(3.5, 14.8)
    ax1.set_ylim(-6, 185)
    ax1.set_xlabel(r"Sublattice refinement $m$ ($\Lambda = \frac{1}{m}\mathbb{Z}^d$)")
    ax1.set_ylabel("Residual packing-to-volume gap (%)")
    ax1.set_title(r"(a) Collapse of Residual Gap vs. Mesh $m$ and Period $L$")
    ax1.grid(True, ls=":", lw=0.45, alpha=0.55)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.3)

    # Panel (b): Certified gap closure across all 4 flagship convex bodies
    bodies = [
        r"$P_8$" + "\n" + r"(Reinhardt '34)",
        r"$B_1^3$" + "\n" + r"(Minkowski '04)",
        r"$P_{12}$" + "\n" + r"(12-gon)",
        r"$B_4^2$" + "\n" + r"($\ell_4$-ball)",
    ]
    vol_p12 = 3.0 * (2.0 - math.sqrt(3.0))
    del_p12 = math.sqrt(3.0) / 2.0
    vol_b4 = (math.gamma(1.25) ** 2) / math.gamma(1.5)
    del_b4 = math.sqrt(math.sqrt(6.0) - 1.5)

    closed_pct = [
        100.0 * (del_p8 - 9000657 / 10640962) / (del_p8 - vol_p8),
        100.0 * (del_b13 - 6751134 / 39728009) / (del_b13 - vol_b13),
        100.0 * (del_p12 - 3600288 / 4284515) / (del_p12 - vol_p12),
        100.0 * (del_b4 - 12000924 / 12408145) / (del_b4 - vol_b4),
    ]
    rem_pct = [100.0 - c for c in closed_pct]
    x = np.arange(len(bodies))
    width = 0.54

    b1 = ax2.bar(x, closed_pct, width, color="#1f4e79", alpha=0.92, label=r"Certified gap closed ($\mathbb{Q}$-exact)")
    ax2.bar(x, rem_pct, width, bottom=closed_pct, color="#d9e2ec", edgecolor="#829ab1",
            lw=0.8, label=r"Remaining open interval to $\mathrm{vol}(\Omega/2)$")
    ax2.axhline(100.0, color="#c0392b", ls="--", lw=1.1)

    for rect, pct in zip(b1, closed_pct):
        ax2.text(rect.get_x() + rect.get_width() / 2.0, pct + 2.2, f"{pct:.1f}%",
                 ha="center", va="bottom", fontsize=9, fontweight="bold", color="#102a43")

    ax2.set_xticks(x)
    ax2.set_xticklabels(bodies)
    ax2.set_ylim(0, 114)
    ax2.set_ylabel("Fraction of packing-to-volume gap (%)")
    ax2.set_title(r"(b) Certified Gap Closure Across Non-Tiling Convex Bodies")
    ax2.grid(True, axis="y", ls=":", lw=0.45, alpha=0.55)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.6)

    fig.savefig(OUT_DIR / "fig2_packing_gap_collapse.pdf")
    fig.savefig(OUT_DIR / "fig2_packing_gap_collapse.png", dpi=200)
    plt.close(fig)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    print("Generated fig1 and fig2 cleanly.")
