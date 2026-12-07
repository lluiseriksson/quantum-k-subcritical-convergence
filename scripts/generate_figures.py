#!/usr/bin/env python3
"""Deterministic 300-DPI figure generator for Cycle #9."""
from __future__ import annotations

import math
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "figures")
os.makedirs(OUT_DIR, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.8,
    "xtick.labelsize": 8.8,
    "ytick.labelsize": 8.8,
    "legend.fontsize": 7.8,
    "figure.dpi": 300,
    "savefig.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def make_fig1():
    """Fig 1: Exact Two-Sided Theta_k(1/ln n) Subcritical Law & C_CSW(k) Enhancement."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.35))

    # Panel (a): C_CSW(k) vs k (strictly increasing from 0.206833 to 0.297553)
    ks = np.arange(1, 41)
    rhos = np.linspace(1e-4, 1.0 - 1e-4, 15000)
    c_csw = []
    for k in ks:
        vals = k * (1.0 - rhos) * np.log(1.0 / (1.0 - rhos * rhos)) / (1.0 + (k - 1.0) * rhos)
        c_csw.append(float(np.max(vals)))
    c_csw = np.array(c_csw)
    c_inf = float(np.max((1.0 - rhos) / rhos * np.log(1.0 / (1.0 - rhos * rhos))))

    ax1.plot(ks, c_csw, color="#c53030", lw=2.3, label=r"Woodbury lifting $C_{\mathrm{CSW}}(k)$ (Theorem 2(a))")
    ax1.axhline(c_inf, color="#1a365d", ls="--", lw=1.6, label=rf"Asymptotic ceiling $C_{{\mathrm{{CSW}}}}(\infty) \approx {c_inf:.4f}$")
    ax1.axhline(c_csw[0], color="#718096", ls=":", lw=1.5, label=rf"Orthogonal-addition baseline $C_{{\mathrm{{CSW}}}}(1) \approx {c_csw[0]:.4f}$")
    ax1.fill_between(ks, c_csw[0], c_csw, color="#feb2b2", alpha=0.30, label=r"Gain over $k = 1$ reduction (up to $+43.9\%$)")
    ax1.scatter([1, 2, 5], [c_csw[0], c_csw[1], c_csw[4]], color="#9b2c2c", edgecolor="white", s=50, zorder=8)
    ax1.annotate(r"$k=2$: $0.2379$", xy=(2, c_csw[1]), xytext=(6.5, 0.228),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=0.9),
                 fontsize=8.0, color="#742a2a", fontweight="bold")
    ax1.set_xlim(1, 40)
    ax1.set_ylim(0.195, 0.312)
    ax1.set_xlabel(r"Excluded state count $k$")
    ax1.set_ylabel(r"Lower asymptotic constant $(\ln n)(1 - c_{\mathrm{opt}})$")
    ax1.set_title(r"(a) Cauchy-Schwarz Woodbury Gain $C_{\mathrm{CSW}}(k)$")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.5)

    # Panel (b): Exact two-sided corridor for k = 2 across n = 10^2 .. 10^40
    log10_n = np.linspace(2.0, 40.0, 400)
    ln_n = log10_n * math.log(10.0)
    lo_gap = c_csw[1] / ln_n
    hi_gap_opt = (5.288339 * 8.0) / ln_n
    hi_gap_8ln2 = (8.0 * math.log(2.0) * 8.0) / ln_n
    eq_gap = 2.0 / (np.power(10.0, np.minimum(log10_n, 10.0)) - 1.0)

    ax2.loglog(np.power(10.0, log10_n), np.minimum(hi_gap_opt, 1.0), color="#1a365d", lw=2.2,
               label=r"Cramer-QR upper bound $\frac{8\kappa_*}{\ln n} \approx \frac{42.31}{\ln n}$")
    ax2.loglog(np.power(10.0, log10_n), np.minimum(hi_gap_8ln2, 1.0), color="#2b6cb0", lw=1.4, ls="--",
               label=r"Elementary $8\ln 2$ bound $\frac{64\ln 2}{\ln n} \approx \frac{44.36}{\ln n}$")
    ax2.loglog(np.power(10.0, log10_n), lo_gap, color="#c53030", lw=2.2,
               label=r"Woodbury lower bound $\frac{0.2379}{\ln n}$")
    ax2.fill_between(np.power(10.0, log10_n), lo_gap, np.minimum(hi_gap_opt, 1.0),
                     color="#bee3f8", alpha=0.35, label=r"Certified $\Theta(1/\ln n)$ corridor ($k=2$)")

    # Plot concrete k=2 lattice gaps (1 - c_ub)
    lat_pts = [
        (24, 1.0 - math.sqrt(17.0 / 25.0), r"$D_4^{\mathbb{C}}$"),
        (240, 1.0 - math.sqrt(25.0 / 32.0), r"$E_8^{\mathbb{C}}$"),
        (196560, 1.0 - math.sqrt(91.0 / 100.0), r"$\Lambda_{24}^{\mathbb{C}}$"),
    ]
    for nv, gv, lbl in lat_pts:
        ax2.scatter([nv], [gv], color="#dd6b20", edgecolor="white", s=58, zorder=9, marker="D")
        ax2.annotate(lbl, xy=(nv, gv), xytext=(nv * 2.5, gv * 1.45),
                     arrowprops=dict(arrowstyle="->", color="#9c4221", lw=0.8),
                     fontsize=7.8, color="#7b341e", fontweight="bold")

    ax2.set_xlim(10, 1e40)
    ax2.set_ylim(1e-3, 1.5)
    ax2.set_xlabel(r"Number of states $n$ (log scale)")
    ax2.set_ylabel(r"Asymptotic gap $1 - c_{\mathrm{opt}}^{\mathbb{C}}(n, 2)$")
    ax2.set_title(r"(b) Two-Sided $\Theta(1/\ln n)$ Corridor at $k = 2$")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.94, fontsize=7.3)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig1_subcritical_corridor_and_csw.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig2():
    """Fig 2: Complex Lattice Woodbury Shattering at k = 2..4 & Fixed-Dimension Quadratic R-vs-C Separation."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.35))

    # Panel (a): Gap gain (1 - c_ub)/(1 - c_eq) across complex lattices for k = 1, 2, 3, 4
    names = [r"$D_4^{\mathbb{C}}$" + "\n" + r"($n=24$)",
             r"$E_8^{\mathbb{C}}$" + "\n" + r"($n=240$)",
             r"$K_{12}^{\mathbb{C}}$" + "\n" + r"($n=756$)",
             r"$\mathrm{BW}_{16}^{\mathbb{C}}$" + "\n" + r"($n=4320$)",
             r"$\Lambda_{24}^{\mathbb{C}}$" + "\n" + r"($n=196560$)"]
    specs = [(24, 2, True), (240, 4, True), (756, 6, False), (4320, 8, False), (196560, 12, False)]
    x = np.arange(len(names))
    w = 0.24
    colors = ["#2b6cb0", "#c53030", "#dd6b20"]
    for idx_k, k in enumerate([2, 3, 4]):
        gains = []
        for n, D, symp in specs:
            b2 = (2.0 * k) / (2.0 * k + D * (k + 1.0))
            a2 = 1.0 - b2
            c_ub = math.sqrt(a2 * a2 + a2 * b2 + (0.5 if symp else 1.0) * b2 * b2)
            c_eq = (n - k - 1.0) / (n - 1.0)
            gains.append((1.0 - c_ub) / (1.0 - c_eq))
        ax1.bar(x + (idx_k - 1) * w, gains, width=w, color=colors[idx_k], alpha=0.88, label=rf"$k = {k}$")
    ax1.set_yscale("log")
    ax1.set_xticks(x)
    ax1.set_xticklabels(names, fontsize=8.0)
    ax1.set_ylim(0.8, 1.2e4)
    ax1.set_ylabel(r"Gap gain $(1 - c_{\mathrm{ub}}) / (1 - c_{\mathrm{eq}})$")
    ax1.set_title(r"(a) Complex Lattice Woodbury Gain vs. Equiangular Cone")
    ax1.legend(loc="upper left", frameon=True, framealpha=0.94, fontsize=8.0)

    # Panel (b): Fixed-dimension quadratic Real-vs.-Complex separation at k = 2, d = 3, 4, 5
    ns = np.logspace(1.5, 5.0, 200)
    for d, col, ls in [(3, "#c53030", "-"), (4, "#2b6cb0", "-"), (5, "#2f855a", "-")]:
        gap_c = ((d - 1.0) / (2.0 * d * d)) * np.power(ns, -1.0 / (d - 1.0))
        gap_r = ((d - 1.0) / (2.0 * d * d)) * np.power(ns, -2.0 / (d - 1.0))
        ax2.loglog(ns, gap_c, color=col, lw=2.1, ls="-", label=rf"$\mathbb{{C}}^{d}$ ($k=2$): $\Theta(n^{{-1/{d-1}}})$")
        ax2.loglog(ns, gap_r, color=col, lw=1.4, ls="--", alpha=0.85, label=rf"$\mathbb{{R}}^{d}$ ($k=2$): $\Theta(n^{{-2/{d-1}}})$")
    ax2.set_xlim(30, 1e5)
    ax2.set_ylim(1e-6, 0.3)
    ax2.set_xlabel(r"Number of states $n$")
    ax2.set_ylabel(r"Scaling envelope of $1 - c_{\mathrm{opt}}^{\mathbb{F}}(n, 2; d)$")
    ax2.set_title(r"(b) Quadratic $\mathbb{R}$-vs.-$\mathbb{C}$ Separation at $k = 2$ ($d \geq 3$)")
    ax2.legend(loc="lower left", ncol=2, frameon=True, framealpha=0.94, fontsize=6.9)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig2_lattice_woodbury_and_fixed_d.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


def make_fig3():
    """Fig 3: Exact Diagonal Purity Barrier (Theorem 4(b)) & Truncation Constant Optimization (Theorem 1(c))."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 4.35))

    # Panel (a): Diagonal purity relaxation f_k(Q) = (3Q + 1/Q - 3)/k vs target 1/(k+1) on valid domains Q > 1/(k+1)
    qs2 = np.linspace(1.0 / 3.0 + 1e-3, 0.95, 400)
    f_base2 = 3.0 * qs2 + 1.0 / qs2 - 3.0
    qs3 = np.linspace(0.25 + 1e-3, 0.95, 400)
    f_base3 = 3.0 * qs3 + 1.0 / qs3 - 3.0
    ax1.plot(qs2, f_base2 / 2.0, color="#c53030", lw=2.2, label=r"$k = 2$: diagonal relaxation $\frac{3Q + 1/Q - 3}{2}$ ($Q > \frac{1}{3}$)")
    ax1.axhline(1.0 / 3.0, color="#c53030", ls="--", lw=1.4, label=r"Conjecture target $\frac{1}{k+1} = \frac{1}{3}$ ($k=2$)")
    ax1.plot(qs3, f_base3 / 3.0, color="#2b6cb0", lw=2.2, label=r"$k = 3$: diagonal relaxation $\frac{3Q + 1/Q - 3}{3}$ ($Q > \frac{1}{4}$)")
    ax1.axhline(1.0 / 4.0, color="#2b6cb0", ls="--", lw=1.4, label=r"Conjecture target $\frac{1}{k+1} = \frac{1}{4}$ ($k=3$)")
    ax1.scatter([0.5], [0.25], color="#742a2a", edgecolor="white", s=68, zorder=9, marker="D")
    ax1.annotate(r"Exact $\rho = I_4/4$: $(Q=\frac{1}{2},\; \frac{1}{4} < \frac{1}{3})$",
                 xy=(0.5, 0.25), xytext=(0.56, 0.14),
                 arrowprops=dict(arrowstyle="->", color="#742a2a", lw=1.0),
                 fontsize=7.8, color="#742a2a", fontweight="bold")
    ax1.set_xlim(0.25, 0.95)
    ax1.set_ylim(0.10, 0.62)
    ax1.set_xlabel(r"Positive-sector mass $Q = \mathrm{Tr}(P_+ \rho)$")
    ax1.set_ylabel(r"Relaxed purity lower bound $\mathrm{Tr}(\rho^2)$")
    ax1.set_title(r"(a) Diagonal Purity Barrier for $k \geq 2$ (Theorem 4(b))")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.94, fontsize=7.1)

    # Panel (b): Truncated ellipsoid function f(y) = y * ln(A + C/y) vs elementary 8 ln 2
    x1 = np.linspace(0.01, 4.0, 400)
    y1 = x1 * np.log(2.0 + 8.0 / x1)
    t_opt = 1.418212
    beta_opt = (t_opt ** 2) / (1.0 + t_opt ** 2)
    theta_opt = t_opt / (1.0 + t_opt)
    x2 = np.linspace(0.01, 2.0 / beta_opt, 400)
    A_opt = 1.0 / (1.0 - theta_opt)
    C_opt = 2.0 / (theta_opt * (1.0 - beta_opt))
    y2 = x2 * np.log(A_opt + C_opt / x2)

    ax2.plot(x1, y1, color="#1a365d", lw=2.2, label=r"Elementary $(\beta,\theta)=(\frac{1}{2},\frac{1}{2})$: $\max = 8\ln 2 \approx 5.545$")
    ax2.plot(x2, y2, color="#c53030", lw=2.2, ls="-.", label=r"Global opt. $(\beta_*,\theta_*)\approx(0.668,0.586)$: $\kappa_* \approx 5.28823$")
    ax2.scatter([4.0, 2.0 / beta_opt], [8.0 * math.log(2.0), float(y2[-1])],
                color=["#1a365d", "#c53030"], edgecolor="white", s=60, zorder=9)
    ax2.annotate(r"$\kappa_* \approx 5.28823$", xy=(2.0 / beta_opt, float(y2[-1])), xytext=(1.55, 5.65),
                 arrowprops=dict(arrowstyle="->", color="#9b2c2c", lw=0.9),
                 fontsize=8.0, color="#742a2a", fontweight="bold")
    ax2.set_xlim(0.0, 4.25)
    ax2.set_ylim(0.0, 6.2)
    ax2.set_xlabel(r"Normalized big-axis count $y = m_0 \Delta_\varepsilon^2 / (2 B^2)$")
    ax2.set_ylabel(r"Packing-exponent envelope $y\ln(A + C/y)$")
    ax2.set_title(r"(b) Truncated Ellipsoid Convolution Constant (Theorem 1(c))")
    ax2.legend(loc="lower right", frameon=True, framealpha=0.94, fontsize=7.2)

    fig.tight_layout()
    out = os.path.join(OUT_DIR, "fig3_purity_barrier_and_truncation.png")
    fig.savefig(out)
    plt.close(fig)
    print(f"Saved {out}")


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
