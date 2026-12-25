#!/usr/bin/env python3
"""Generate all four 300-DPI figures for Draft 3 of the Cerny automata manuscript."""

from __future__ import annotations

# Standard Library
import argparse
from fractions import Fraction
import hashlib
import importlib.util
import pathlib
import sys

# Third-Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.patches as mpatches
import matplotlib.pyplot as plt
import numpy as np

_DRAFT_DIR = pathlib.Path(__file__).resolve().parents[1]
_CERT_PATH = _DRAFT_DIR / 'verifiers' / 'cerny_certificates.py'
_CERT_SPEC = importlib.util.spec_from_file_location('cerny_certificates', _CERT_PATH)
assert _CERT_SPEC is not None and _CERT_SPEC.loader is not None
cc = importlib.util.module_from_spec(_CERT_SPEC)
sys.modules.setdefault('cerny_certificates', cc)
_CERT_SPEC.loader.exec_module(cc)

DEFAULT_OUTDIR = pathlib.Path(__file__).resolve().parent

NAVY = '#1B4F72'
DARK_NAVY = '#163A54'
GOLD = '#D49B1A'
AMBER_BG = '#FDF6E7'
GREEN = '#1E6B45'
GREEN_BG = '#EAF5EF'
RED = '#A62626'
RED_BG = '#FBEAEA'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
MUTED = '#4A5568'
INK = '#1A1A1A'
TEAL = '#2B7A78'
SLATE_BLUE = '#5B8FB9'


def sha256_file(path):
    """Return hex SHA-256 digest of a file."""
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def configure_style():
    """Set crisp, publication-grade matplotlib defaults."""
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': MUTED,
        'axes.linewidth': 0.9,
        'axes.labelcolor': INK,
        'xtick.color': INK,
        'ytick.color': INK,
        'text.color': INK,
        'grid.color': '#D7E0E8',
        'grid.linewidth': 0.7,
        'grid.linestyle': '--',
        'savefig.facecolor': 'white',
        'figure.facecolor': 'white',
    })


def make_hero_graphic(outpath, dpi=300):
    """Page-1 Hero: physical width 6.19 x 1.78 in (all glyphs >= 8.0 pt at 0.96\\linewidth)."""
    fig_w, fig_h = 6.19, 1.78
    print_width_in = 6.193
    scale = print_width_in / fig_w
    fig = plt.figure(figsize=(fig_w, fig_h), dpi=dpi)
    gs = fig.add_gridspec(
        1, 3, width_ratios=[1.12, 1.05, 1.05],
        left=0.095, right=0.988, top=0.825, bottom=0.255, wspace=0.40,
    )
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])

    font_sizes = []

    def fpt(sz):
        font_sizes.append(float(sz))
        return sz

    # Panel A: Explicit Cubic-Plus-Quadratic Synchronization Frontier
    ns_a = np.unique(np.concatenate([
        np.arange(60, 220, 4),
        np.geomspace(220, 1600, 90).astype(int),
        np.array([158, 159, 724, 1000, 1101]),
    ]))
    shitov_c = 8257.0 / 49923.0
    y_pf = np.array([1000.0 * cc.pin_frankl_bound(int(n)) / (n ** 3) for n in ns_a])
    y_1_5 = np.array([1000.0 * cc.closed_poly_1_5_bound(int(n)) / (n ** 3) for n in ns_a])
    y_7_5 = np.array([1000.0 * cc.closed_poly_7_5_bound(int(n)) / (n ** 3) for n in ns_a])

    ax_a.plot(ns_a, y_pf, color=MUTED, linestyle='--', linewidth=1.2, zorder=2)
    ax_a.plot(ns_a, y_7_5, color=SLATE_BLUE, linestyle=':', linewidth=1.3, zorder=3)
    ax_a.plot(ns_a, y_1_5, color=NAVY, linewidth=1.7, zorder=4)
    ax_a.axhline(1000.0 * shitov_c, color=GREEN, linestyle='-.', linewidth=1.0, zorder=1)

    y159 = 1000.0 * cc.closed_poly_1_5_bound(159) / (159 ** 3)
    ax_a.scatter([159], [y159], color=NAVY, s=30, edgecolors='white', linewidths=0.7, zorder=6)
    ax_a.annotate(
        'n=159', xy=(159, y159), xytext=(72, 165.62),
        fontsize=fpt(8.0), fontweight='bold', color=DARK_NAVY,
        arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.9),
    )
    y_ref = 1000.0 * 165566213.0 / (1000.0 ** 3)
    ax_a.scatter([1000], [y_ref], color=RED, marker='X', s=34, zorder=6)
    ax_a.annotate(
        'uncapped +1/6 fails', xy=(1000, y_ref), xytext=(95, 165.14),
        fontsize=fpt(8.0), fontweight='bold', color=RED,
        arrowprops=dict(arrowstyle='->', color=RED, lw=0.9),
    )
    ax_a.text(980, 166.96, 'PF', fontsize=fpt(8.0), color=MUTED, fontweight='bold')
    ax_a.text(470, 167.38, '+7/5n²', fontsize=fpt(8.0), color=SLATE_BLUE, fontweight='bold', ha='right')
    ax_a.set_xscale('log')
    ax_a.set_xlim(55, 1650)
    ax_a.set_ylim(164.95, 167.85)
    ax_a.set_xticks([60, 200, 1000])
    ax_a.get_xaxis().set_major_formatter(matplotlib.ticker.ScalarFormatter())
    ax_a.set_yticks([165.4, 166.7, 167.6])
    ax_a.set_xlabel('States n (log)', fontsize=fpt(8.0), fontweight='bold', labelpad=2)
    ax_a.set_ylabel('10³ U(n)/n³', fontsize=fpt(8.0), fontweight='bold', labelpad=2)
    ax_a.set_title('(A) Explicit Cubic Bound', fontsize=fpt(8.6), fontweight='bold', color=DARK_NAVY, pad=5)
    ax_a.grid(True, which='major', zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)
    ax_a.tick_params(labelsize=fpt(8.0), pad=1.5)

    # Panel B: C_n vs W_n Rank-Wall Barrier
    ns_b = np.arange(3, 11)
    rt_c = (ns_b - 1) ** 2
    rt_w = ns_b ** 2 - 3 * ns_b + 3
    sum_c = np.array([sum(cc.cmax_cerny(int(n), k) for k in range(2, int(n) + 1)) for n in ns_b])

    ax_b.fill_between(ns_b[1:], rt_c[1:], sum_c[1:], color=RED, alpha=0.14, zorder=1)
    ax_b.plot(ns_b, sum_c, color=RED, linewidth=1.6, marker='o', markersize=3.2, zorder=4)
    ax_b.plot(ns_b, rt_c, color=NAVY, linewidth=1.6, marker='s', markersize=3.0, zorder=4)
    ax_b.plot(ns_b, rt_w, color=GOLD, linewidth=1.6, marker='^', markersize=3.2, zorder=4)
    ax_b.text(3.05, 113, r'$\mathbf{\sum c_{\max}(C_n)}$', fontsize=fpt(8.0), fontweight='bold', color=RED)
    ax_b.text(7.55, 76, '(n−1)²', fontsize=fpt(8.0), fontweight='bold', color=DARK_NAVY, ha='right')
    ax_b.text(10.15, 22, 'rt(Wₙ)', fontsize=fpt(8.0), fontweight='bold', color='#9A6B00', ha='right')
    ax_b.text(3.05, 50, 'Δc=q−1', fontsize=fpt(8.0), color=MUTED, style='italic')
    ax_b.set_xlim(2.7, 10.35)
    ax_b.set_ylim(0, 134)
    ax_b.set_xticks([4, 6, 8, 10])
    ax_b.set_yticks([0, 40, 80, 120])
    ax_b.set_xlabel('States n', fontsize=fpt(8.0), fontweight='bold', labelpad=2)
    ax_b.set_ylabel('Length', fontsize=fpt(8.0), fontweight='bold', labelpad=1.5)
    ax_b.set_title('(B) Cₙ vs. Wₙ Rank Wall', fontsize=fpt(8.6), fontweight='bold', color=DARK_NAVY, pad=5)
    ax_b.grid(True, zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)
    ax_b.tick_params(labelsize=fpt(8.0), pad=1.5)

    # Panel C: Q-RREF & Power-of-Two Parity Savings
    ns_c = np.arange(4, 33)
    sav_eul = np.array([cc.kari_eulerian_bound(int(n)) - cc.eulerian_pow2_bound(int(n)) for n in ns_c])
    sav_av = np.array([cc.szykula_avoiding_bound(int(n)) - cc.avoiding_pivot_bound(int(n)) for n in ns_c])
    p2_ns = np.array([4, 8, 16, 32])
    p2_vals = np.array([cc.kari_eulerian_bound(int(n)) - cc.eulerian_pow2_bound(int(n)) for n in p2_ns])

    ax_c.plot(ns_c, sav_av, color=TEAL, linewidth=1.6, zorder=3)
    ax_c.plot(ns_c, sav_eul, color=NAVY, linewidth=1.6, zorder=4)
    ax_c.scatter(p2_ns, p2_vals, color=GOLD, edgecolors=DARK_NAVY, linewidths=0.7, marker='*', s=56, zorder=6)
    ax_c.text(24.0, 86, 'Avoid', fontsize=fpt(8.0), fontweight='bold', color=TEAL, ha='right')
    ax_c.text(32.3, 35, 'Euler', fontsize=fpt(8.0), fontweight='bold', color=DARK_NAVY, ha='right')
    ax_c.annotate(
        '2ᵐ −1', xy=(16, 21), xytext=(5.5, 48),
        fontsize=fpt(8.0), fontweight='bold', color='#8C5B00',
        arrowprops=dict(arrowstyle='->', color='#8C5B00', lw=0.9),
    )
    ax_c.set_xlim(3, 33.5)
    ax_c.set_ylim(-2, 102)
    ax_c.set_xticks([4, 16, 32])
    ax_c.set_yticks([0, 30, 60, 90])
    ax_c.set_xlabel('States n', fontsize=fpt(8.0), fontweight='bold', labelpad=2)
    ax_c.set_ylabel('Steps saved', fontsize=fpt(8.0), fontweight='bold', labelpad=1.5)
    ax_c.set_title('(C) RREF & 2ᵐ Savings', fontsize=fpt(8.6), fontweight='bold', color=DARK_NAVY, pad=5)
    ax_c.grid(True, zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)
    ax_c.tick_params(labelsize=fpt(8.0), pad=1.5)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {
        'figsize_in': (fig_w, fig_h),
        'aspect': round(fig_w / fig_h, 2),
        'pixels': (int(round(fig_w * dpi)), int(round(fig_h * dpi))),
        'print_width_in': print_width_in,
        'print_scale': round(scale, 4),
        'min_print_font_pt': round(min(font_sizes) * scale, 2),
        'max_print_font_pt': round(max(font_sizes) * scale, 2),
    }


def make_discovery_architecture(outpath, dpi=300):
    """Figure 1: Proof Architecture & 13/16 Unconditional Lean Trust Boundary."""
    fig, ax = plt.subplots(figsize=(12.6, 5.45), dpi=dpi)
    fig.subplots_adjust(left=0.01, right=0.99, top=0.985, bottom=0.015)
    ax.set_xlim(0, 12.6)
    ax.set_ylim(0, 5.45)
    ax.axis('off')

    headers = [
        (0.15, 3.85, '1. WHAT WAS ESTABLISHED (GROUPS 1–5)', DARK_NAVY),
        (4.35, 3.85, '2. PROOF & CERTIFICATION PIPELINE', NAVY),
        (8.55, 3.90, '3. LEAN TRUST BOUNDARY (16 CLAIMS)', GREEN),
    ]
    for x0, w, title, col in headers:
        rect = mpatches.FancyBboxPatch(
            (x0, 4.96), w, 0.38, boxstyle='round,pad=0.02,rounding_size=0.07',
            facecolor=col, edgecolor='none',
        )
        ax.add_patch(rect)
        ax.text(x0 + w / 2, 5.15, title, color='white', ha='center', va='center',
                fontsize=9.1, fontweight='bold')

    def card(x0, y0, w, h, title, lines, bg=TINT, border=RULE, accent=NAVY, step=0.22):
        box = mpatches.FancyBboxPatch(
            (x0, y0), w, h, boxstyle='round,pad=0.02,rounding_size=0.07',
            facecolor=bg, edgecolor=border, linewidth=1.0,
        )
        ax.add_patch(box)
        bar = mpatches.Rectangle((x0, y0), 0.09, h, facecolor=accent, edgecolor='none')
        ax.add_patch(bar)
        ax.text(x0 + 0.19, y0 + h - 0.14, title, color=DARK_NAVY, ha='left', va='top',
                fontsize=8.6, fontweight='bold')
        y_cur = y0 + h - 0.37
        for ln in lines:
            ax.text(x0 + 0.19, y_cur, ln, color=INK, ha='left', va='top', fontsize=7.8)
            y_cur -= step

    # Column 1
    card(0.15, 3.82, 3.85, 1.00, 'Group 1 (Thms 1, 3, 8, 11, 14): Cubic Bound', [
        '• Primal–dual SOS optimality of Shitov 8257/49923',
        '• rt(A) ≤ ⌊8257/49923·n³ + 1/5·n²⌋ (crosses PF at n=159)',
        '• Un-capped dual refutes +1/6·n² at n=1000 (+4,839)',
    ], bg=TINT, accent=NAVY)
    card(0.15, 2.70, 3.85, 1.00, 'Group 2 (Thms 17–18, Props 19–20): RREF Bounds', [
        '• Pivot projection: Eulerian < Kari & Avoid < Szykuła (n≥5)',
        '• Complement-sum parity: extra −1 at all n = 2ᵐ ≥ 4',
        '• Closed end-to-end on DFA (Fin n) α in AutomatonBounds',
    ], bg=TINT, accent=TEAL)
    card(0.15, 1.58, 3.85, 1.00, 'Group 3 (Thms 22–32): Extremals & Sporadics', [
        r'• Exact $c_{\max}(C_n,k)$ & $c_{\max}(W_n,k) = c_{\max}(C_n,k) - (q-1)$',
        r'• Frobenius $\mathrm{rt}(W_n) = F(n-1,n)+2 = n^2-3n+3$; $e_{\max} = n$',
        r'• Rank wall $\sum c_{\max} > (n-1)^2$ ($n\geq 4$) & all 8 sporadic profiles',
    ], bg=TINT, accent=GOLD)
    card(0.15, 0.64, 3.85, 0.82, 'Groups 4–5 (Thms 33–55): Sinks & Censuses', [
        '• Rystsov n(n−1)/2 vs. binary sink maxima n=2..5 (1,3,6,9<10)',
        '• Complete avoiding (n≤5) & Eulerian (3≤n≤6; n=4 max rt=5)',
    ], bg=TINT, accent=RED)

    # Column 2
    card(4.35, 3.82, 3.85, 1.00, 'Stage A: Exact Rational Dual & DFA Bridge', [
        '• Unconditional Frankl, Pin/de Bondt & Szykuła Lem. 2',
        '• 13-block geometric harmonic UB 323/184 (n≥601)',
        '• Regimes A/B/C + pure-kernel unimodal bridge (159..842)',
    ], bg=PANEL, accent=NAVY)
    card(4.35, 2.70, 3.85, 1.00, 'Stage B: DFA Krylov & Q-Linear Subspaces', [
        '• Submodule.finrank pivots + pairing u ↔ 1−u parity',
        '• Ascending Krylov flags & decreasing-size tournament',
        '• Direct DFA theorem proofs with C₅ collision check',
    ], bg=PANEL, accent=TEAL)
    card(4.35, 1.58, 3.85, 1.00, 'Stage C: Pair Potentials & Semigroup Duality', [
        '• One-sided (−1) pair merge distance V_M & cyclic gaps',
        '• Sylvester–Frobenius non-membership in ⟨n−1, n⟩',
        '• Pure-kernel bitmask verifier for all 8 sporadics (n=3..6)',
    ], bg=PANEL, accent=GOLD)
    card(4.35, 0.64, 3.85, 0.82, 'Stage D: Zero-Float BFS & Kernel Certs', [
        '• Canonical Sₙ×S₂ BFS censuses (10,180 & 4,129 classes)',
        '• SmallProfiles & Sink5 (n=2..5) pure-kernel certs',
    ], bg=PANEL, accent=RED)

    # Column 3: Updated 13 / 16 unconditional pure-kernel + 3 / 16 cert (0 external hypotheses)
    card(8.55, 2.22, 3.90, 2.60, 'Pure-Kernel Lean 4 Exact: 13 / 16 (0 Ext. Hyp.)', [
        '• Thm 8 & Props 7, 10: DFA cubic & Pin–Frankl bounds',
        '  (pure-kernel Frankl 1982, Pin/de Bondt & Szykuła Lem. 2)',
        '• SOS barrier, crossovers (159, 724, 1101) & n=1000 refutation',
        '• DFA-level Eulerian, pseudo-Eul. & avoid (Thm 18, Props 19–20)',
        '• Q-RREF pivot theorems, 2ᵐ parity & C₅ collision',
        '• All-(n,k) Cₙ/Wₙ laws, Frobenius rt(Wₙ), rank wall',
        '• Rystsov, n=2..5 sinks (Thm 35, Props 36–38), 8 sporadics',
        '• Zero sorry, zero native_decide, 3 std axioms only',
    ], bg=GREEN_BG, border=GREEN, accent=GREEN, step=0.26)
    card(8.55, 0.64, 3.90, 1.42, 'Deterministic Exact Certificates Only: 3 / 16', [
        '• Thm 14: Coupled LP (15/25) & telescoping (42/58) scans',
        '• Thms 32, 55: Avoid, Eulerian & general binary censuses,',
        '  and large-orbit arbitrary-alphabet n≤4 spectra',
        '• Self-contained zero-float int/Fraction Python scripts',
    ], bg=RED_BG, border=RED, accent=RED, step=0.24)

    arrow_kw = dict(arrowstyle='->', color=MUTED, lw=1.3, mutation_scale=11)
    for ym in (4.32, 3.20, 2.08, 1.05):
        ax.annotate('', xy=(4.32, ym), xytext=(4.03, ym), arrowprops=arrow_kw)
    for ym1, ym2 in ((4.32, 4.25), (3.20, 3.65), (2.08, 2.85), (1.05, 1.30)):
        ax.annotate('', xy=(8.52, ym2), xytext=(8.23, ym1), arrowprops=arrow_kw)

    strip = mpatches.FancyBboxPatch(
        (0.15, 0.08), 12.30, 0.42, boxstyle='round,pad=0.02,rounding_size=0.06',
        facecolor=DARK_NAVY, edgecolor='none',
    )
    ax.add_patch(strip)
    ax.text(
        6.30, 0.29,
        'Lean 4 CernyAutomata:  30 files · 353 queried decls · 87 compared theorems · '
        '220 sanity decls · 0 proof-side sorry · 0 native_decide · 0 ext. hyp. · Unrefereed',
        color='white', ha='center', va='center', fontsize=7.5, fontweight='bold',
    )

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (12.6, 5.45), 'pixels': (int(12.6 * dpi), int(5.45 * dpi))}


def make_explicit_cubic_regimes(outpath, dpi=300):
    """Figure 2: Theorems 1, 3, 6, 7, 10 SOS barrier, crossover hierarchy, n=1000 refutation, 3-regime map."""
    fig, axes = plt.subplots(2, 2, figsize=(10.8, 6.2), dpi=dpi)
    fig.subplots_adjust(left=0.075, right=0.975, top=0.930, bottom=0.085, wspace=0.25, hspace=0.36)
    ax_a, ax_b, ax_c, ax_d = axes.ravel()

    shitov_c = 8257.0 / 49923.0
    g = 125.0 / 258.0
    x0 = 25.0 / 129.0

    # (a) Cubic SOS envelope + p-step Lemma 3 slack
    xs = np.linspace(0.0, 0.48, 300)
    f_excess = -1000.0 / 6.0 * ((xs - x0) ** 2) * (xs + 50.0 / 129.0)
    ax_a.plot(xs, f_excess, color=NAVY, linewidth=2.0)
    ax_a.axhline(0.0, color=MUTED, linestyle='--', linewidth=1.0)
    ax_a.scatter([x0], [0.0], color=GOLD, edgecolors=DARK_NAVY, s=65, zorder=5)
    ax_a.annotate(
        r'Unique saddle $x_0 = 25/129 \approx 0.1938$' + '\n' + r'($F(x_0,g) = 8257/49923$)',
        xy=(x0, 0.0), xytext=(0.245, -3.5), fontsize=8.3, fontweight='bold', color=DARK_NAVY,
        arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=1.0),
        bbox=dict(boxstyle='round,pad=0.25', facecolor=AMBER_BG, edgecolor=GOLD, lw=0.8),
    )
    ax_a.set_xlim(0.0, 0.48)
    ax_a.set_ylim(-14.5, 1.5)
    ax_a.set_xlabel(r'Scaled threshold $x = \rho / n$', fontsize=9.2, fontweight='bold')
    ax_a.set_ylabel(r'Cubic envelope gap ($\times 10^{-3}$)', fontsize=9.2, fontweight='bold')
    ax_a.set_title('(a) Dual Cubic SOS & Scaled Lemma 3 (Thms 1, 3)', fontsize=10.2,
                   fontweight='bold', color=DARK_NAVY, pad=7)
    ax_a.grid(True, zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)

    ins = ax_a.inset_axes([0.15, 0.19, 0.43, 0.39])
    zs = np.linspace(x0 / 4.0, x0, 100)
    for y_val, lbl, col in ((x0, 'y=x₀', TEAL), (1.0 / 3.0, 'y=1/3', NAVY), (g, 'y=g', RED)):
        u_opt = (2.0 * y_val - x0) / 4.0
        slack = 2.0 * ((zs - u_opt) ** 2) + 2.0 * (x0 - u_opt) * y_val
        ins.plot(zs, 100.0 * slack, color=col, linewidth=1.4, label=lbl)
    ins.axhline(0.0, color=MUTED, linestyle=':', linewidth=0.8)
    ins.set_title(r'Thm 3 slack $10^2(\Lambda_{\mathrm{L3}}-y^2/2)$', fontsize=7.6, fontweight='bold', pad=2)
    ins.set_xlabel(r'$z \in [x_0/4, x_0]$', fontsize=7.4, labelpad=1)
    ins.set_xticks([0.05, 0.10, 0.15, 0.20])
    ins.tick_params(labelsize=7.2)
    ins.legend(fontsize=7.0, loc='upper right', frameon=True, framealpha=0.92, handlelength=1.2)
    ins.grid(True, linewidth=0.5)

    # (b) Universal Cubic Hierarchy & Pin-Frankl Crossovers
    ns_b = np.unique(np.concatenate([
        np.arange(15, 80, 3),
        np.geomspace(80, 1450, 110).astype(int),
        np.array([15, 25, 42, 58, 100, 128, 159, 361, 415, 724, 1101]),
    ]))
    y_pf = np.array([1000.0 * cc.pin_frankl_bound(int(n)) / (n ** 3) for n in ns_b])
    y_szy = np.array([1000.0 * cc.szykula_poly_bound(int(n)) / (n ** 3) for n in ns_b])
    y_7_5 = np.array([1000.0 * cc.closed_poly_7_5_bound(int(n)) / (n ** 3) for n in ns_b])
    y_1_5 = np.array([1000.0 * cc.closed_poly_1_5_bound(int(n)) / (n ** 3) for n in ns_b])
    ns_tel = np.unique(np.concatenate([np.arange(20, 160, 2), np.geomspace(160, 1030, 48).astype(int)]))
    y_tel = np.array([1000.0 * cc.telescoping_dual_bound(int(n)) / (n ** 3) for n in ns_tel])

    ax_b.plot(ns_b, y_pf, color=MUTED, linestyle='--', linewidth=1.6, label='Pin–Frankl (1983)')
    ax_b.plot(ns_b, y_szy, color=GOLD, linewidth=1.6, label='Szykuła Thm 11 (cross 724)')
    ax_b.plot(ns_b, y_7_5, color=SLATE_BLUE, linestyle=':', linewidth=1.7, label=r'$+7/5\,n^2$ poly (cross 1,101)')
    ax_b.plot(ns_b, y_1_5, color=NAVY, linewidth=2.1, label=r'Thm 8 $+1/5\,n^2$ (cross 159)')
    ax_b.plot(ns_tel, y_tel, color=TEAL, linewidth=1.6, linestyle='-.', label='Sharpened tel. (42 / 58)')
    ax_b.axhline(1000.0 * shitov_c, color=GREEN, linestyle=':', linewidth=1.2, label='Shitov limit 8257/49923')

    pts = [
        (58, 1000.0 * cc.telescoping_dual_bound(58) / (58 ** 3), '58', TEAL, (-22, -16)),
        (159, 1000.0 * cc.closed_poly_1_5_bound(159) / (159 ** 3), '159', NAVY, (-34, -18)),
        (724, 1000.0 * cc.szykula_poly_bound(724) / (724 ** 3), '724', '#9A6B00', (-42, -26)),
        (1101, 1000.0 * cc.closed_poly_7_5_bound(1101) / (1101 ** 3), '1,101', SLATE_BLUE, (-24, -26)),
    ]
    for xn, yn, lbl, col, ofs in pts:
        ax_b.scatter([xn], [yn], color=col, edgecolors='white', s=44, zorder=6)
        ax_b.annotate(lbl, xy=(xn, yn), xytext=ofs, textcoords='offset points',
                      fontsize=8.2, fontweight='bold', color=col,
                      arrowprops=dict(arrowstyle='->', color=col, lw=0.8))

    ax_b.set_xscale('log')
    ax_b.set_xlim(25, 1250)
    ax_b.set_ylim(165.0, 168.4)
    ax_b.set_xlabel('Number of states n (log scale)', fontsize=9.2, fontweight='bold')
    ax_b.set_ylabel(r'Normalized bound $10^3\,U(n)/n^3$', fontsize=9.2, fontweight='bold')
    ax_b.set_title('(b) Universal Cubic Bounds & Pin–Frankl Crossovers', fontsize=10.2,
                   fontweight='bold', color=DARK_NAVY, pad=7)
    ax_b.legend(loc='upper right', fontsize=7.6, frameon=True, facecolor='white', edgecolor=RULE)
    ax_b.grid(True, which='major', zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)

    # (c) n = 1000 un-capped telescoping dual refuting +1/6 n^2
    rhos = np.arange(120, 322, 2)
    shitov_1000 = Fraction(8257, 49923) * (1000 ** 3)
    c2_eff = np.array([
        float((cc.dual_upper_uncapped(1000, int(r), 484) - shitov_1000) / (1000 ** 2))
        for r in rhos
    ])
    peak_val = float((cc.dual_upper_uncapped(1000, 200, 484) - shitov_1000) / (1000 ** 2))

    ax_c.plot(rhos, c2_eff, color=NAVY, linewidth=2.0, label='Un-capped telescoping dual')
    ax_c.axhline(1.0 / 5.0, color=GREEN, linestyle='--', linewidth=1.5, label=r'Proved $c_2 = 1/5 = 0.2000$ (165,594,707)')
    ax_c.axhline(1.0 / 6.0, color=RED, linestyle=':', linewidth=1.6, label=r'Refuted $c_2 = 1/6 \approx 0.1667$ (165,561,374)')
    ax_c.fill_between(rhos, 1.0 / 6.0, c2_eff, where=(c2_eff > 1.0 / 6.0), color=RED, alpha=0.22, zorder=2)
    ax_c.scatter([200], [peak_val], color=RED, marker='X', s=64, zorder=6)
    ax_c.annotate(
        'Peak at ρ = 200: floor 165,566,213\n(+4,839 above +1/6·n² ceiling)',
        xy=(200, peak_val), xytext=(222, 0.118), fontsize=8.1, fontweight='bold', color=RED,
        arrowprops=dict(arrowstyle='->', color=RED, lw=1.0),
        bbox=dict(boxstyle='round,pad=0.25', facecolor=RED_BG, edgecolor=RED, lw=0.8),
    )
    ax_c.set_xlim(120, 320)
    ax_c.set_ylim(-0.08, 0.235)
    ax_c.set_xlabel(r'First large-gap corank $\rho$ at $n = 1{,}000$ ($\gamma = 484$)', fontsize=9.2, fontweight='bold')
    ax_c.set_ylabel(r'Effective $n^2$ coeff $(U_{\mathrm{dual}} - B^* n^3)/n^2$', fontsize=9.2, fontweight='bold')
    ax_c.set_title(r'(c) Un-Capped Dual Refutation at $n=1{,}000$ (Thm 11)', fontsize=10.2,
                   fontweight='bold', color=DARK_NAVY, pad=7)
    ax_c.legend(loc='lower left', fontsize=7.5, frameon=True, facecolor='white', edgecolor=RULE)
    ax_c.grid(True, zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)

    # (d) Exact 3-Regime + 684-Integer Bridge Proof Map
    ns_bc = np.arange(843, 1151)
    y_beta0 = np.array([((int(n) + 8) // 9 + 1) / float(n) for n in ns_bc])
    ax_d.axvspan(0, 159, color=PANEL, alpha=0.95, zorder=0)
    ax_d.fill_between([159, 1150], [g, g], [0.50, 0.50], color='#D8E6F0', alpha=0.90, zorder=1)
    ax_d.fill_between([159, 843], [0, 0], [g, g], color=AMBER_BG, alpha=0.95, zorder=1)
    ax_d.fill_between(ns_bc, np.zeros_like(y_beta0), y_beta0, color=GREEN_BG, alpha=0.95, zorder=1)
    ax_d.fill_between(ns_bc, y_beta0, np.full_like(y_beta0, g), color='#DFEFE8', alpha=0.95, zorder=1)
    ax_d.axvline(159, color=DARK_NAVY, linewidth=1.4, linestyle='-')
    ax_d.axvline(843, color=GREEN, linewidth=1.4, linestyle='--')
    ax_d.plot([159, 1150], [g, g], color=NAVY, linewidth=1.5)
    ax_d.plot([159, 1150], [0.50, 0.50], color=RULE, linewidth=0.9, linestyle='-')
    ax_d.plot(ns_bc, y_beta0, color=TEAL, linewidth=1.35)
    ax_d.plot([843, 1150], [1.0 / 9.0, 1.0 / 9.0], color=MUTED, linewidth=0.8, linestyle=':')
    ax_d.plot([159, 1150], [x0, x0], color=RED, linewidth=1.2, linestyle=':')

    ax_d.text(79.5, 0.245, 'Small n (1..158)\nFrankl sum', ha='center', va='center',
              rotation=90, fontsize=7.6, fontweight='bold', color=MUTED)
    ax_d.annotate(
        'Regime A (ρ > γ, μ = 0; n ≥ 159)',
        xy=(501, 0.492), xytext=(501, 0.542), ha='center', va='center',
        fontsize=7.9, fontweight='bold', color=DARK_NAVY,
        arrowprops=dict(arrowstyle='->', color=DARK_NAVY, lw=0.8),
    )
    ax_d.text(501, 0.31, '684-Integer Unimodal Bridge\n159 ≤ n ≤ 842\n(pure-kernel certified)',
              ha='center', va='center', fontsize=8.4, fontweight='bold', color='#8C5B00')
    ax_d.text(1010, 0.33, 'Regime C (n ≥ 843)\nβ = ρ, 13-block\nH ≤ 323/184',
              ha='center', va='center', fontsize=7.6, fontweight='bold', color=GREEN)
    ax_d.text(1010, 0.055, 'Regime B (n ≥ 601)\nρ < β₀ = ⌈n/9⌉+1\n(asymptote 1/9)',
              ha='center', va='center', fontsize=7.1, fontweight='bold', color=TEAL)
    ax_d.text(1146, x0 + 0.014, 'Saddle x₀ = 25/129', ha='right', va='bottom',
              fontsize=7.2, fontweight='bold', color=RED)
    ax_d.set_xlim(0, 1150)
    ax_d.set_ylim(0.0, 0.575)
    ax_d.set_xticks([1, 159, 400, 601, 843, 1100])
    ax_d.set_yticks([0.0, 1.0 / 9.0, x0, 0.35, g])
    ax_d.set_yticklabels(['0', '1/9', '25/129', '0.35', '125/258'])
    ax_d.set_xlabel('Number of states n', fontsize=9.2, fontweight='bold')
    ax_d.set_ylabel(r'Scaled first large-gap index $\rho / n$', fontsize=9.2, fontweight='bold')
    ax_d.set_title('(d) Thm 8 Three-Regime & 684-Integer Bridge Map', fontsize=10.2,
                   fontweight='bold', color=DARK_NAVY, pad=7)
    ax_d.spines['top'].set_visible(False)
    ax_d.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (10.8, 6.2), 'pixels': (int(10.8 * dpi), int(6.2 * dpi))}


def make_cerny_wielandt_extremals(outpath, eu_data, av_data, dpi=300):
    """Figure 3: Compression laws, binary Eulerian n=6 census, SC avoiding n=5 census, sink split."""
    fig, axes = plt.subplots(2, 2, figsize=(10.8, 5.8), dpi=dpi)
    fig.subplots_adjust(left=0.072, right=0.975, top=0.925, bottom=0.095, wspace=0.26, hspace=0.38)
    ax_a, ax_b, ax_c, ax_d = axes.ravel()

    # (a) Stage-wise compression c_max(C_8, k) vs c_max(W_8, k)
    ks = np.arange(2, 9)
    c8 = np.array([cc.cmax_cerny(8, int(k)) for k in ks])
    w8 = np.array([cc.cmax_wielandt(8, int(k)) for k in ks])
    w_bar = 0.36
    ax_a.bar(ks - w_bar / 2, c8, w_bar, color=NAVY, label=r'Černý $\mathcal{C}_8$ ($\sum=70$, $\mathrm{rt}=49$)', zorder=3)
    ax_a.bar(ks + w_bar / 2, w8, w_bar, color=GOLD, label=r'Wielandt $\mathcal{W}_8$ ($\sum=65$, $\mathrm{rt}=43$)', zorder=3)
    for idx, k in enumerate(ks):
        diff = int(c8[idx] - w8[idx])
        top = max(c8[idx], w8[idx])
        lbl = f'Δ={diff}' if diff > 0 else 'Δ=0'
        ax_a.text(k, top + 0.65, lbl, ha='center', va='bottom',
                  fontsize=9.0, fontweight='bold' if diff > 0 else 'normal',
                  color=RED if diff > 0 else MUTED)
    ax_a.text(
        6.05, 22.8,
        'Exact gap for all (n, k):\n'
        r'$c_{\max}(\mathcal{C}_n, k) - c_{\max}(\mathcal{W}_n, k) = \lfloor n/k \rfloor - 1$' + '\n'
        r'Rank-wall ratios $\sum c_{\max} / \mathrm{rt}$:' + '\n'
        r'$\mathcal{C}_8$: 70/49 · $\mathcal{W}_8$: 65/43 · $\mathcal{K}_6$: 29/25 · $\mathcal{R}_5$: 19/16',
        fontsize=8.0, color=INK, va='top', ha='center',
        bbox=dict(boxstyle='round,pad=0.26', facecolor=TINT, edgecolor=RULE, lw=0.8),
    )
    ax_a.set_xticks(ks)
    ax_a.set_ylim(0, 34.0)
    ax_a.set_xlabel('Subset size k', fontsize=10.0, fontweight='bold')
    ax_a.set_ylabel(r'Worst-case compression $c_{\max}(\mathcal{A}, k)$', fontsize=10.0, fontweight='bold')
    ax_a.set_title(r'(a) $\mathcal{C}_8$ vs. $\mathcal{W}_8$ Compression (Thms 24, 28, Prop. 29)', fontsize=10.0,
                   fontweight='bold', color=DARK_NAVY, pad=6)
    ax_a.legend(loc='upper right', fontsize=8.4, frameon=True, facecolor='white', edgecolor=RULE)
    ax_a.grid(axis='y', zorder=0)
    ax_a.spines['top'].set_visible(False)
    ax_a.spines['right'].set_visible(False)

    # (b) Complete Binary Eulerian Census at n=6 (4,129 classes) + n=4 inset
    eu6 = eu_data[6]['rt_hist']
    xs6 = sorted(eu6)
    ys6 = [eu6[k] for k in xs6]
    cols6 = [RED if x == 14 else NAVY for x in xs6]
    ax_b.bar(xs6, ys6, color=cols6, width=0.72, zorder=3)
    for x, y in zip(xs6, ys6):
        if y <= 46 or x == 6:
            ax_b.text(x, y + 18, str(y), ha='center', va='bottom',
                      fontsize=8.6, fontweight='bold' if x == 14 else 'normal',
                      color=RED if x == 14 else INK)
    ax_b.annotate(
        'Unique extremal rt = 14\n(15 unreachable)', xy=(14, 65), xytext=(10.1, 345),
        fontsize=8.8, fontweight='bold', color=RED,
        arrowprops=dict(arrowstyle='->', color=RED, lw=1.0),
        bbox=dict(boxstyle='round,pad=0.25', facecolor=RED_BG, edgecolor=RED, lw=0.8),
    )
    ax_b.set_xticks(xs6)
    ax_b.set_ylim(0, 1080)
    ax_b.set_xlabel(r'Exact reset threshold $\mathrm{rt}(\mathcal{A})$', fontsize=10.2, fontweight='bold')
    ax_b.set_ylabel(r'Binary Eulerian classes ($S_6 \times S_2$)', fontsize=10.2, fontweight='bold')
    ax_b.set_title('(b) Binary Eulerian Census at n=6 (Thm 55, 4,129 Classes)', fontsize=9.8,
                   fontweight='bold', color=DARK_NAVY, pad=6)
    ax_b.grid(axis='y', zorder=0)
    ax_b.spines['top'].set_visible(False)
    ax_b.spines['right'].set_visible(False)

    ins_b = ax_b.inset_axes([0.56, 0.59, 0.41, 0.36])
    eu4 = eu_data[4]['rt_hist']
    xs4 = sorted(eu4)
    ys4 = [eu4[k] for k in xs4]
    ins_b.bar(xs4, ys4, color=[RED if x == 5 else TEAL for x in xs4], width=0.65, zorder=3)
    for x, y in zip(xs4, ys4):
        ins_b.text(x, y + 0.8, str(y), ha='center', va='bottom', fontsize=8.2,
                   fontweight='bold' if x == 5 else 'normal', color=RED if x == 5 else INK)
    ins_b.set_title('n=4 (34 classes; max rt=5)', fontsize=8.4, fontweight='bold', pad=2)
    ins_b.set_xticks(xs4)
    ins_b.set_ylim(0, 27)
    ins_b.tick_params(labelsize=7.2)
    ins_b.grid(axis='y', linewidth=0.5)

    # (c) Complete SC Binary Avoiding Spectrum at n=5 (10,180 classes)
    av5 = av_data['sc_avoiding'][5]['hist']
    xs5 = sorted(av5)
    ys5 = [av5[k] for k in xs5]
    cols5 = [RED if x == 8 else TEAL for x in xs5]
    ax_c.bar(xs5, ys5, color=cols5, width=0.70, zorder=3)
    for x, y in zip(xs5, ys5):
        ax_c.text(x, y + 95, f'{y:,}', ha='center', va='bottom',
                  fontsize=8.6, fontweight='bold' if x == 8 else 'normal',
                  color=RED if x == 8 else INK)
    ax_c.text(
        6.15, 3450,
        'SC Binary Census (OEIS A245686):\n'
        'n=2: 2 (max 2) · n=3: 21 (max 3)\n'
        'n=4: 395 (max 6) · n=5: 10,180 (max 8)\n'
        'Ternary n=3 witness achieves at = 4 = 2n−2',
        fontsize=8.8, color=INK, ha='center', va='top',
        bbox=dict(boxstyle='round,pad=0.30', facecolor=AMBER_BG, edgecolor=GOLD, lw=0.8),
    )
    ax_c.set_xticks(xs5)
    ax_c.set_ylim(0, 5050)
    ax_c.set_xlabel(r'Max avoiding threshold $\max_q \mathrm{at}(\mathcal{A}, q)$', fontsize=10.2, fontweight='bold')
    ax_c.set_ylabel(r'SC binary sync classes ($S_5 \times S_2$)', fontsize=10.2, fontweight='bold')
    ax_c.set_title('(c) SC Binary Avoiding Census at n=5 (Thm 55, 10,180 Classes)', fontsize=9.6,
                   fontweight='bold', color=DARK_NAVY, pad=6)
    ax_c.grid(axis='y', zorder=0)
    ax_c.spines['top'].set_visible(False)
    ax_c.spines['right'].set_visible(False)

    # (d) Subclass Sharpness & Binary Sink Alphabet Separation
    ns_d = np.arange(2, 11)
    y_cerny = (ns_d - 1) ** 2
    ns_w = np.arange(3, 11)
    y_wiel = ns_w ** 2 - 3 * ns_w + 3
    y_rys = ns_d * (ns_d - 1) // 2
    y_mono = ns_d - 1
    ns_bs = np.array([2, 3, 4, 5, 6])
    y_bs = np.array([1, 3, 6, 9, 13])

    ax_d.plot(ns_d, y_cerny, color=NAVY, linewidth=2.0, marker='s', markersize=4.5,
              label=r'Černý / Circular / Orientable $(n-1)^2$')
    ax_d.plot(ns_w, y_wiel, color=GOLD, linewidth=1.8, marker='^', markersize=4.8,
              label=r'Wielandt $\mathcal{W}_n$: $n^2-3n+3$')
    ax_d.plot(ns_d, y_rys, color=GREEN, linewidth=1.9, marker='o', markersize=4.5,
              label=r'Rystsov $(n-1)$-letter sink $n(n-1)/2$')
    ax_d.plot(ns_bs, y_bs, color=RED, linewidth=2.0, linestyle='--', marker='D', markersize=5.2,
              label='Binary sink (exact n≤5; witness n=6)')
    ax_d.plot(ns_d, y_mono, color=MUTED, linewidth=1.5, linestyle=':', marker='v', markersize=4.0,
              label=r'Order-monotonic $n-1$')

    ax_d.annotate(
        'Binary sink:\nmax 9 < 10 (n=5)\nwitness 13 < 15 (n=6)',
        xy=(5.08, 9.0), xytext=(6.65, 10.5), fontsize=8.6, fontweight='bold', color=RED,
        arrowprops=dict(arrowstyle='->', color=RED, lw=1.0),
        bbox=dict(boxstyle='round,pad=0.23', facecolor=RED_BG, edgecolor=RED, lw=0.8),
    )
    ax_d.set_xlim(1.7, 10.3)
    ax_d.set_ylim(0, 86)
    ax_d.set_xticks(ns_d)
    ax_d.set_xlabel('Number of states n', fontsize=10.2, fontweight='bold')
    ax_d.set_ylabel(r'Sharp reset threshold $\mathrm{rt}(\mathcal{A})$', fontsize=10.2, fontweight='bold')
    ax_d.set_title('(d) Subclass Thresholds & Binary Sink Drop (Thms 33, 35)', fontsize=9.8,
                   fontweight='bold', color=DARK_NAVY, pad=6)
    ax_d.legend(loc='upper left', fontsize=8.6, frameon=True, facecolor='white', edgecolor=RULE)
    ax_d.grid(True, zorder=0)
    ax_d.spines['top'].set_visible(False)
    ax_d.spines['right'].set_visible(False)

    fig.savefig(outpath, dpi=dpi)
    plt.close(fig)
    return {'figsize_in': (10.8, 5.8), 'pixels': (int(10.8 * dpi), int(5.8 * dpi))}


def build_parser():
    """Build CLI parser with paired short and long flags."""
    parser = argparse.ArgumentParser(
        description='Generate all four 300-DPI figures for Draft 3.'
    )
    parser.add_argument(
        '-o', '--outdir', default=str(DEFAULT_OUTDIR),
        help='Output directory for PNG figures and figures.out.',
    )
    parser.add_argument(
        '-d', '--dpi', type=int, default=300,
        help='Raster output resolution in DPI (default: 300).',
    )
    return parser


def main(argv=None):
    parser = build_parser()
    args = parser.parse_args(argv)
    configure_style()
    outdir = pathlib.Path(args.outdir).resolve()
    outdir.mkdir(parents=True, exist_ok=True)

    eu_data = cc.verify_binary_eulerian_census(eulerian_max_n=6)
    av_data = cc.verify_binary_sc_avoiding_census(avoiding_max_n=5)

    meta = {
        'hero_graphic.png': make_hero_graphic(outdir / 'hero_graphic.png', dpi=args.dpi),
        'discovery_architecture.png': make_discovery_architecture(outdir / 'discovery_architecture.png', dpi=args.dpi),
        'explicit_cubic_regimes.png': make_explicit_cubic_regimes(outdir / 'explicit_cubic_regimes.png', dpi=args.dpi),
        'cerny_wielandt_extremals.png': make_cerny_wielandt_extremals(
            outdir / 'cerny_wielandt_extremals.png', eu_data, av_data, dpi=args.dpi
        ),
    }

    lines = ['=== Cerny Synchronizing Automata Figures Receipt ===', f'dpi: {args.dpi}']
    for fname in (
        'hero_graphic.png',
        'discovery_architecture.png',
        'explicit_cubic_regimes.png',
        'cerny_wielandt_extremals.png',
    ):
        fpath = outdir / fname
        info = meta[fname]
        extra = ''
        if 'min_print_font_pt' in info:
            extra = (
                f' aspect={info["aspect"]} print_scale={info["print_scale"]}x '
                f'print_font_pt=[{info["min_print_font_pt"]}, {info["max_print_font_pt"]}]'
            )
        lines.append(f'{fname}: sha256={sha256_file(fpath)} pixels={info["pixels"]}{extra}')
    receipt_text = '\n'.join(lines) + '\n'
    (outdir / 'figures.out').write_text(receipt_text, encoding='utf-8')
    sys.stdout.write(receipt_text)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
