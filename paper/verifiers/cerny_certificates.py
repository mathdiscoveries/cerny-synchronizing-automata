#!/usr/bin/env python3
"""Deterministic zero-float exact verifiers for Cerny synchronizing automata.

Covers all finite-n coupled LP solves, discrete telescoping and Abel
crossovers, Q-RREF / power-of-two bounds, Cerny/Wielandt/sporadic laws,
sink bounds, and exhaustive small-n canonical automaton censuses.
"""

from __future__ import annotations

# Standard Library
import argparse
from collections import Counter, deque
from fractions import Fraction
import functools
import itertools
import json
import math
import pathlib
import sys

_H_SCALE = 10 ** 18


def fdiv(num, den):
    """Exact rational division without floating point."""
    return Fraction(num, den)


def ffloor(val):
    """Exact integer floor of a rational Fraction or int."""
    fval = Fraction(val)
    return fval.numerator // fval.denominator


def fstr(val):
    """Format rational Fraction cleanly as p/q or integer string."""
    fval = Fraction(val)
    if fval.denominator == 1:
        return str(fval.numerator)
    return f'{fval.numerator}/{fval.denominator}'


def floor_log2_pos(val):
    """Return floor(log2(val)) for positive integer val."""
    return int(val).bit_length() - 1


def ceil_log2_pos(val):
    """Return ceil(log2(val)) for positive integer val."""
    return (int(val) - 1).bit_length()


def is_pow2_ge4(n):
    """True when n is a power of two with n >= 4."""
    return n >= 4 and (n & (n - 1)) == 0


def sum_binom2(u):
    """Sum_{j=2}^u j*(j+1)/2 = (u+2)*(u+1)*u/6 - 1 for u >= 1."""
    if u < 2:
        return 0
    return ((u + 2) * (u + 1) * u) // 6 - 1


def pin_frankl_bound(n):
    """Exact Pin-Frankl bound (n^3 - n)/6 - 1 for n >= 4, else (n-1)^2."""
    if n <= 3:
        return (n - 1) * (n - 1)
    return (n * n * n - n) // 6 - 1


def szykula_poly_bound(n):
    """Szykula (2018) Theorem 11 floor polynomial bound."""
    num = 85059 * (n ** 3) + 90024 * (n ** 2) + 196504 * n - 10648
    return num // 511104


def closed_poly_1_5_bound(n):
    """Theorem 8 all-n DFA bound floor((8257/49923) n^3 + (1/5) n^2)."""
    return (41285 * (n ** 3) + 49923 * (n ** 2)) // 249615


def closed_poly_7_5_bound(n):
    """Coarser two-term floor((8257/49923) n^3 + (7/5) n^2)."""
    return (41285 * (n ** 3) + 349461 * (n ** 2)) // 249615


def szykula_lemma10_bound(n):
    """Szykula (2018) discrete Lemma 10 k-optimized bound."""
    if n < 8:
        return pin_frankl_bound(n)
    half = n // 2
    nh = n - half
    t_nh = nh * (nh + 1) * (nh + 2) // 6
    t_n = n * (n + 1) * (n + 2) // 6
    tail = t_n - (n * (n + 1) // 2) - t_nh
    best = pin_frankl_bound(n)
    for k in range(1, n // 8 + 1):
        b1 = k * (3 * n * n - 64 * k * k + 144 * k + 13) // 12
        c_mid = t_nh - k * (k + 1) * (k + 2) // 6
        b2 = k * (n - 1) + c_mid
        cand = max(b1, b2) + tail
        if cand < best:
            best = cand
    return best


@functools.lru_cache(maxsize=8)
def _harmonic_bounds_table(max_m=600):
    """Outward-rounded scaled integer prefix sums of 1/(r+1)."""
    h_lo = [0] * (max_m + 2)
    h_hi = [0] * (max_m + 2)
    for r in range(1, max_m + 1):
        den = r + 1
        h_lo[r + 1] = h_lo[r] + (_H_SCALE // den)
        h_hi[r + 1] = h_hi[r] + ((_H_SCALE + den - 1) // den)
    return h_lo, h_hi


@functools.lru_cache(maxsize=4096)
def telescoping_dual_bound(n):
    """Zero-log rational telescoping dual bound for finite n."""
    if n <= 3:
        return (n - 1) * (n - 1)
    pf = pin_frankl_bound(n)
    rystsov_sink = n * (n - 1) // 2
    m = (n - 1) // 2
    tail = sum(u * (u + 1) // 2 for u in range(m + 2, n))
    lam_all_small = 1 + sum(
        min((j + 1) * (j + 2) // 2, 2 * m) for j in range(1, m + 1)
    )
    best_rho = max(rystsov_sink, lam_all_small + tail)

    gamma = max(1, min(m, (125 * n) // 258))
    k_val = gamma * (m - gamma + 1)
    top_save = (m * (m * m - 1) - gamma * (gamma - 1) * (gamma - 2)) // 6
    pf_raw = (n * n * n - n) // 6
    h_lo_tab, h_hi_tab = _harmonic_bounds_table(max(600, gamma))

    j_small = []
    j_idx = 1
    while (j_idx + 1) * (j_idx + 2) // 2 < 2 * gamma:
        j_small.append((j_idx + 1) * (j_idx + 2) // 2)
        j_idx += 1
    n_small = len(j_small)
    full_step_cost = 2 * k_val + 2 * gamma

    small_2m_pref = [0] * (m + 2)
    for j in range(1, m + 1):
        small_2m_pref[j + 1] = small_2m_pref[j] + min(
            (j + 1) * (j + 2) // 2, 2 * m
        )

    beta_min = 1
    while beta_min * (beta_min + 1) < k_val:
        beta_min += 1
    beta_0 = (n + 8) // 9 + 1
    beta_candidates = [beta_min]
    if beta_0 > beta_min and beta_0 <= gamma and beta_0 * (beta_0 + 1) >= k_val:
        beta_candidates.append(beta_0)

    cand_totals = []
    for beta_choice in beta_candidates:
        best_rho = max(rystsov_sink, lam_all_small + tail)
        for rho in range(1, m + 1):
            if (rho + 1) * (rho + 2) // 2 <= 2 * m:
                continue
            if rho > gamma:
                tot_int = (
                    1
                    + small_2m_pref[rho]
                    + pf_raw
                    - (rho * (rho + 1) * (rho + 2)) // 6
                )
                if tot_int > best_rho:
                    best_rho = tot_int
                continue
            beta = max(rho, beta_choice)
            lim_j = min(rho - 1, n_small)
            if beta < gamma:
                m_num = k_val * (gamma - beta) + (m - gamma + 1) * beta * gamma
                m_den = beta * gamma
            else:
                m_num = m - gamma + 1
                m_den = 1
            early_int = 1
            t_sum_lt_beta = 0
            for idx_s in range(lim_j):
                fj = j_small[idx_s]
                t_max = (fj + 1) // 2
                if t_max < beta:
                    early_int += fj
                    t_sum_lt_beta += 2 * t_max
                else:
                    early_int += fj + 2 * k_val
            if rho - 1 > lim_j:
                early_int += (rho - 1 - lim_j) * full_step_cost
            base_int = (
                early_int
                + pf_raw
                - (rho * (rho + 1) * (rho + 2)) // 6
                - top_save
            )
            if beta < gamma:
                ef_lo = (t_sum_lt_beta * m_num * _H_SCALE) // m_den
                ef_hi = (t_sum_lt_beta * m_num * _H_SCALE + m_den - 1) // m_den
                mid_lin = (k_val * (gamma - beta) * _H_SCALE) // 2
                h_lo = h_lo_tab[gamma] - h_lo_tab[beta]
                h_hi = h_hi_tab[gamma] - h_hi_tab[beta]
                q_lo = (base_int * _H_SCALE + ef_lo - mid_lin + k_val * h_lo) // _H_SCALE
                q_hi = (base_int * _H_SCALE + ef_hi - mid_lin + k_val * h_hi) // _H_SCALE
                if q_lo == q_hi:
                    tot_int = q_lo
                else:
                    h_ex = sum(Fraction(1, r + 1) for r in range(beta, gamma))
                    tot_f = (
                        Fraction(base_int, 1)
                        + Fraction(t_sum_lt_beta * m_num, m_den)
                        - Fraction(k_val * (gamma - beta), 2)
                        + k_val * h_ex
                    )
                    tot_int = tot_f.numerator // tot_f.denominator
            else:
                tot_int = base_int + (t_sum_lt_beta * m_num) // m_den
            if tot_int > best_rho:
                best_rho = tot_int
        cand_totals.append(best_rho)
    return min(pf, min(cand_totals))


def simplex_max_fraction(c_vec, a_mat, b_vec):
    """Exact Bareiss Bland simplex max c^T x s.t. A x <= b, x >= 0."""
    m_rows = len(a_mat)
    n_vars = len(c_vec)
    width = n_vars + m_rows + 1
    tab = []
    for i in range(m_rows):
        slacks = [1 if j == i else 0 for j in range(m_rows)]
        tab.append([int(x) for x in a_mat[i]] + slacks + [int(b_vec[i])])
    obj = [-int(x) for x in c_vec] + [0] * (m_rows + 1)
    basis = [n_vars + i for i in range(m_rows)]
    den = 1

    while True:
        piv_col = next(
            (col for col in range(n_vars + m_rows) if obj[col] < 0), -1
        )
        if piv_col == -1:
            break
        piv_row = -1
        for r in range(m_rows):
            a_rc = tab[r][piv_col]
            if a_rc > 0:
                if piv_row == -1:
                    piv_row = r
                else:
                    lhs = tab[r][-1] * tab[piv_row][piv_col]
                    rhs = tab[piv_row][-1] * a_rc
                    if lhs < rhs or (lhs == rhs and basis[r] < basis[piv_row]):
                        piv_row = r
        if piv_row == -1:
            raise ValueError('Unbounded LP in simplex_max_fraction')
        piv_val = tab[piv_row][piv_col]
        piv_r = tab[piv_row]
        for r in range(m_rows):
            if r != piv_row:
                fac = tab[r][piv_col]
                row_r = tab[r]
                tab[r] = [
                    (piv_val * row_r[k] - fac * piv_r[k]) // den
                    for k in range(width)
                ]
        fac = obj[piv_col]
        obj = [
            (piv_val * obj[k] - fac * piv_r[k]) // den for k in range(width)
        ]
        den = piv_val
        basis[piv_row] = piv_col

    dual_y = [Fraction(obj[n_vars + i], den) for i in range(m_rows)]
    if any(yi < 0 for yi in dual_y):
        raise ValueError('Negative dual multiplier')
    for j in range(n_vars):
        lhs = sum(Fraction(a_mat[i][j]) * dual_y[i] for i in range(m_rows))
        if lhs < Fraction(c_vec[j]):
            raise ValueError('Dual feasibility check failed')
    dual_obj = sum(Fraction(b_vec[i]) * dual_y[i] for i in range(m_rows))
    if dual_obj != Fraction(obj[-1], den):
        raise ValueError('Strong duality mismatch')
    return dual_obj, dual_y


def coupled_shitov_lp_bound(n):
    """Dual-certified finite-n coupled Shitov LP bound for n >= 4."""
    m = (n - 1) // 2
    tail_exact = sum_binom2(n - 1) - sum_binom2(m + 1)
    best = 0

    for rho in range(1, m + 2):
        if rho <= m and ((rho + 1) * (rho + 2)) // 2 <= 2 * m:
            continue
        l0 = 1
        for j in range(1, rho):
            l0 += min(2 * m, ((j + 1) * (j + 2)) // 2)
        if rho >= 3 and n >= 4 and 2 * m >= 6:
            l0 -= 1
        if rho == m + 1:
            best = max(best, l0 + tail_exact)
            continue

        num_z = m - rho + 1
        total_vars = m + 1 + num_z
        c_vec = [0] * m + [1] * (1 + num_z)
        a_mat = []
        b_vec = []

        for t0 in range(1, m + 1):
            cap = sum(
                1 for j in range(1, rho)
                if ((j + 1) * (j + 2)) // 2 >= 2 * t0 - 1
            )
            row = (
                [1 if t >= t0 else 0 for t in range(1, m + 1)]
                + [0] * (1 + num_z)
            )
            a_mat.append(row)
            b_vec.append(cap)

        row_l0 = [0] * total_vars
        row_l0[m] = 1
        a_mat.append(row_l0)
        b_vec.append(l0)

        row_coup = [-2 * t for t in range(1, m + 1)] + [1] + [0] * num_z
        a_mat.append(row_coup)
        b_vec.append(1)

        for idx, r in enumerate(range(rho, m + 1)):
            zc = m + 1 + idx
            r1 = [0] * total_vars
            r1[zc] = 1
            a_mat.append(r1)
            b_vec.append(((r + 1) * (r + 2)) // 2)

            r2 = (
                [-2 * t if t <= r else 0 for t in range(1, m + 1)]
                + [0] * (1 + num_z)
            )
            r2[zc] = 1
            a_mat.append(r2)
            b_vec.append(1 + 2 * r)

        dual_val, _ = simplex_max_fraction(c_vec, a_mat, b_vec)
        tot = ffloor(dual_val) + tail_exact
        if tot > best:
            best = tot
    return min(best, pin_frankl_bound(n))


def lp_abel_bridge_bound(n):
    """Exact O(n) integer Abel-summation dual bound on Coupled Shitov LP."""
    m = (n - 1) // 2
    if m < 1:
        return 0
    pf_raw = (n * n * n - n) // 6
    tail = sum_binom2(n - 1) - sum_binom2(m + 1)
    l0_all = 1
    for j in range(1, m + 1):
        bj = ((j + 1) * (j + 2)) // 2
        l0_all += min(2 * m, bj)
    if m >= 2 and n >= 4 and 2 * m >= 6:
        l0_all -= 1
    best = max((n - 1) * (n - 1), l0_all + tail)

    s_early = 0
    sum_tau = 0
    save_m = (m * (m - 1)) // 2
    for rho in range(1, m + 1):
        if rho >= 2:
            jm = rho - 1
            bj = ((jm + 1) * (jm + 2)) // 2
            if jm >= 3 and bj > 2 * m:
                s_early += bj - 2 * m
            tj = (bj + 1) // 2
            sum_tau += min(m, tj)
        if ((rho + 1) * (rho + 2)) // 2 <= 2 * m:
            continue
        pin_save = 1 if (rho >= 3 and n >= 4 and 2 * m >= 6) else 0
        cand0 = pf_raw - s_early - pin_save
        cand1 = pf_raw - s_early - pin_save - save_m + 2 * sum_tau
        cand = min(cand0, cand1)
        if cand > best:
            best = cand
    return best


def dual_upper_uncapped(n, rho, gamma):
    """Exact un-capped telescoping dual upper bound at beta = rho."""
    m = (n - 1) // 2
    k_val = gamma * (m - gamma + 1)
    h_sum = sum(Fraction(1, j + 1) for j in range(rho, gamma))
    top_save = (m * (m * m - 1) - gamma * (gamma - 1) * (gamma - 2)) // 6
    return (
        Fraction(1)
        + Fraction((2 * k_val + 2 * gamma) * (rho - 1))
        + Fraction(n ** 3 - n - rho * (rho + 1) * (rho + 2), 6)
        - Fraction(k_val * (gamma - rho), 2)
        + k_val * h_sum
        - Fraction(top_save)
    )


def scan_crossovers(fn_lhs, fn_rhs, start_n=4, max_n=1200):
    """Return (first_strict, perm_strict, tail_checked_max) for lhs < rhs."""
    beats = [n for n in range(start_n, max_n + 1) if fn_lhs(n) < fn_rhs(n)]
    first_n = beats[0] if beats else None
    perm_n = None
    if beats:
        for cand in beats:
            if all(fn_lhs(k) < fn_rhs(k) for k in range(cand, max_n + 1)):
                perm_n = cand
                break
    return first_n, perm_n, max_n


def kari_eulerian_bound(n):
    """Kari (2003) bound (n - 1)(n - 2) + 1."""
    return (n - 1) * (n - 2) + 1


def eulerian_pivot2a_bound(n):
    """Pre-parity Q-RREF Pivot 2A Eulerian bound n^2 - (L + 2)n + 2^{L + 1} - 1."""
    l_val = floor_log2_pos(n - 1)
    return n * n + (1 << (l_val + 1)) - (l_val + 2) * n - 1


def eulerian_szykula26_raw(n):
    """Backward-compatible alias for `eulerian_pivot2a_bound` (pre-parity Pivot 2A)."""
    return eulerian_pivot2a_bound(n)


def szykula26_cor20_discrete(n):
    """Szykula (2026) Section 2.8.3 discrete Corollary 20 Eulerian bound."""
    k = n - 2
    return k * n + k - 1 - sum(ceil_log2_pos(i) for i in range(2, k + 1))


def eulerian_pow2_bound(n):
    """Eulerian and pseudo-Eulerian reset bound with 2^m parity -1 (Theorem 18, Proposition 19)."""
    return eulerian_pivot2a_bound(n) - (1 if is_pow2_ge4(n) else 0)


def szykula_avoiding_bound(n):
    """Szykula (2018) Corollary 5 avoiding bound (n - 1)(n - 2) + 2."""
    return (n - 1) * (n - 2) + 2


def avoiding_pivot_bound(n):
    """Avoiding bound: Proposition 20 for synchronizing strongly connected
    DFAs with n >= 4; the n = 3 value 4 is Szykula (2018) Corollary 5."""
    if n == 3:
        return 4
    r_val = floor_log2_pos(n - 3)
    return (n - 2) * (n - 1 - r_val) + (1 << (r_val + 1))


def cmax_cerny(n, k):
    """Closed-form c_max(C_n, k)."""
    q = n // k
    return q * (2 * n + 1 - k * (q + 1))


def cmax_wielandt(n, k):
    """Closed-form c_max(W_n, k)."""
    q = n // k
    return q * (2 * n - k * (q + 1)) + 1


def build_fwd_tables(trans, n):
    """Bitmask forward image lookup tables per subset."""
    tables = []
    for f in trans:
        tbl = [0] * (1 << n)
        for mask in range(1, 1 << n):
            lsb = mask & -mask
            q = lsb.bit_length() - 1
            tbl[mask] = tbl[mask ^ lsb] | (1 << f[q])
        tables.append(tbl)
    return tables


def build_pre_tables(trans, n):
    """Bitmask preimage lookup tables per subset."""
    tables = []
    for f in trans:
        inv_bit = [0] * n
        for q in range(n):
            inv_bit[f[q]] |= 1 << q
        tbl = [0] * (1 << n)
        for mask in range(1, 1 << n):
            lsb = mask & -mask
            q = lsb.bit_length() - 1
            tbl[mask] = tbl[mask ^ lsb] | inv_bit[q]
        tables.append(tbl)
    return tables


def build_mask_tables(trans, n):
    """Split binary/general forward tables for fast BFS."""
    return build_fwd_tables(trans, n)


def is_strongly_connected(trans, n):
    """True iff the underlying transition digraph on Fin n is strongly connected."""
    adj = [set() for _ in range(n)]
    rev = [set() for _ in range(n)]
    for f in trans:
        for u in range(n):
            v = f[u]
            adj[u].add(v)
            rev[v].add(u)
    for g in (adj, rev):
        vis = 1
        dq = deque([0])
        while dq:
            u = dq.popleft()
            for v in g[u]:
                bit = 1 << v
                if not (vis & bit):
                    vis |= bit
                    dq.append(v)
        if vis != (1 << n) - 1:
            return False
    return True


def is_synchronizing(trans, n):
    """Pairwise reachability criterion for synchronizing DFA."""
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    idx_map = {p: i for i, p in enumerate(pairs)}
    rev = [[] for _ in pairs]
    vis = 0
    dq = deque()
    for i, (u, v) in enumerate(pairs):
        for f in trans:
            x, y = f[u], f[v]
            if x == y:
                if not ((vis >> i) & 1):
                    vis |= 1 << i
                    dq.append(i)
            else:
                tgt = idx_map[(x, y) if x < y else (y, x)]
                rev[tgt].append(i)
    while dq:
        cur = dq.popleft()
        for prv in rev[cur]:
            if not ((vis >> prv) & 1):
                vis |= 1 << prv
                dq.append(prv)
    return vis == (1 << len(pairs)) - 1


def rt_bfs_table(n, mask_tables):
    """Return exact reset threshold rt(A), or -1 if non-synchronizing."""
    full = (1 << n) - 1
    dist = [-1] * (1 << n)
    dist[full] = 0
    dq = deque([full])
    while dq:
        cur = dq.popleft()
        d = dist[cur]
        if (cur & (cur - 1)) == 0:
            return d
        for tbl in mask_tables:
            nxt = tbl[cur]
            if dist[nxt] < 0:
                dist[nxt] = d + 1
                dq.append(nxt)
    return -1


def rt_and_avoiding(trans, n):
    """Exact reset threshold rt(A) and all avoiding thresholds [at(A, q)]."""
    fwd = build_fwd_tables(trans, n)
    full = (1 << n) - 1
    dist = [-1] * (1 << n)
    dist[full] = 0
    dq = deque([full])
    rt = -1
    at = [None] * n
    rem_at = n
    while dq:
        cur = dq.popleft()
        d = dist[cur]
        if rt == -1 and cur.bit_count() == 1:
            rt = d
        for q in range(n):
            if at[q] is None and not ((cur >> q) & 1):
                at[q] = d
                rem_at -= 1
        if rt != -1 and rem_at == 0:
            break
        for tbl in fwd:
            nxt = tbl[cur]
            if dist[nxt] < 0:
                dist[nxt] = d + 1
                dq.append(nxt)
    return rt, at


def corank_thresholds(trans, n):
    """Compute exact lambda_j = min{|w| : |Q.w| <= n - j} for 0 <= j <= n - 1."""
    fwd = build_fwd_tables(trans, n)
    full = (1 << n) - 1
    dist = {full: 0}
    dq = deque([full])
    lam = [None] * n
    lam[0] = 0
    found = 1
    while dq and found < n:
        cur = dq.popleft()
        d = dist[cur]
        c = cur.bit_count()
        for j in range(1, n):
            if c <= n - j and lam[j] is None:
                lam[j] = d
                found += 1
        if found >= n:
            break
        for tbl in fwd:
            nxt = tbl[cur]
            if nxt not in dist:
                dist[nxt] = d + 1
                dq.append(nxt)
    return lam


def cmax_emax_profile(trans, n):
    """Exact subset-size profiles c_max(A, k) and e_max(A, k)."""
    pre = build_pre_tables(trans, n)
    pair_d = {}
    dq = deque()
    for u in range(n):
        for v in range(u + 1, n):
            for f in trans:
                if f[u] == f[v] and (u, v) not in pair_d:
                    pair_d[(u, v)] = 1
                    dq.append((u, v))
                    break
    while dq:
        a, b = dq.popleft()
        d = pair_d[(a, b)]
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) in pair_d:
                    continue
                for f in trans:
                    x, y = f[u], f[v]
                    if x > y:
                        x, y = y, x
                    if (x, y) == (a, b):
                        pair_d[(u, v)] = d + 1
                        dq.append((u, v))
                        break
    cmax = {}
    for k in range(2, n + 1):
        mx = 0
        for comb in itertools.combinations(range(n), k):
            c_val = min(
                pair_d[(comb[i], comb[j])]
                for i in range(k)
                for j in range(i + 1, k)
            )
            if c_val > mx:
                mx = c_val
        cmax[k] = mx

    emax = {}
    for k in range(1, n):
        mx = 0
        for comb in itertools.combinations(range(n), k):
            s0 = 0
            for u in comb:
                s0 |= 1 << u
            vis = {s0: 0}
            q = deque([s0])
            best_s = None
            while q:
                cur = q.popleft()
                d = vis[cur]
                if cur.bit_count() > k:
                    best_s = d
                    break
                for pt in pre:
                    nxt = pt[cur]
                    if nxt not in vis:
                        vis[nxt] = d + 1
                        q.append(nxt)
            if best_s is not None and best_s > mx:
                mx = best_s
        emax[k] = mx
    return cmax, emax


def _exact_extension_len(pre, s0, size_k):
    vis = {s0: 0}
    dq = deque([s0])
    while dq:
        cur = dq.popleft()
        d = vis[cur]
        if cur.bit_count() > size_k:
            return d
        for pt in pre:
            nxt = pt[cur]
            if nxt not in vis:
                vis[nxt] = d + 1
                dq.append(nxt)
    return None


def canon_sc_binary(a, b, n):
    """Exact O(n^2) S_n x S_2 canonical form for strongly connected (a, b)."""
    best = None
    for f0, f1 in ((a, b), (b, a)):
        for start in range(n):
            perm = [start]
            seen = 1 << start
            idx = 0
            while idx < len(perm):
                u = perm[idx]
                idx += 1
                for nxt in (f0[u], f1[u]):
                    bit = 1 << nxt
                    if not (seen & bit):
                        seen |= bit
                        perm.append(nxt)
            inv = [0] * n
            for i, pv in enumerate(perm):
                inv[pv] = i
            cand = (
                tuple(inv[f0[perm[i]]] for i in range(n)),
                tuple(inv[f1[perm[i]]] for i in range(n)),
            )
            if best is None or cand < best:
                best = cand
    return best


def _sn_map_representatives(maps, n):
    """Return unique S_n-conjugacy class representatives for maps on [0..n-1]."""
    invs = []
    for p in itertools.permutations(range(n)):
        inv = [0] * n
        for i, pv in enumerate(p):
            inv[pv] = i
        invs.append((p, inv))
    reps = {}
    for m in maps:
        best = min(
            tuple(inv[m[p[i]]] for i in range(n)) for p, inv in invs
        )
        reps.setdefault(best, m)
    return [reps[k] for k in sorted(reps)]


@functools.lru_cache(maxsize=1)
def verify_cubic_sos_and_primal():
    """Verify Shitov constant, cubic SOS barrier, Lemma 3 barrier, primal k=20."""
    g = Fraction(125, 258)
    x0 = Fraction(25, 129)
    h = g * (Fraction(1, 2) - g)
    shitov_c = Fraction(7, 48) + Fraction(2 * 15625, 1597536)
    unred_den = 1597536 // 2
    unred_num = 7 * (unred_den // 48) + 15625
    unred_gcd = math.gcd(unred_num, unred_den)
    typo_gcd = math.gcd(132121, unred_den)
    if shitov_c != Fraction(unred_num, unred_den) or shitov_c != Fraction(8257, 49923):
        raise AssertionError('Shitov constant identity failed')
    if unred_gcd != 16 or typo_gcd != 1:
        raise AssertionError('GCD mismatch for Shitov constant')
    if h != Fraction(125, 16641):
        raise AssertionError('shitovH mismatch')

    # Check cubic SOS identity on exact grid
    for x in [Fraction(p, 129) for p in (0, 10, 25, 40, 62, 100)]:
        lhs = (
            Fraction(7, 48)
            - (x ** 3) / 6
            - (h * (g - 5 * x)) / 2
            + (g ** 3) / 6
            - shitov_c
        )
        rhs = -Fraction(1, 6) * ((x - x0) ** 2) * (x + 2 * x0)
        if lhs != rhs or lhs > 0:
            raise AssertionError('Cubic SOS envelope mismatch')

    # Check p-step Lemma 3 SOS slack >= 0 for y in [x0, g], z in [0, x0] (including right endpoint g)
    for y_num in list(range(25, 61, 5)) + [62]:
        y = Fraction(y_num, 129)
        if y == Fraction(62, 129):
            y = g
        for z_num in range(0, 26, 5):
            z = Fraction(z_num, 129)
            primal_lam = 2 * x0 * z if z < x0 / 4 else 2 * z * z + x0 * z + (x0 ** 2) / 8
            lam_b = primal_lam + 2 * (x0 - z) * y
            if lam_b < (y ** 2) / 2 or (z < x0 and lam_b <= (y ** 2) / 2):
                raise AssertionError('Lemma 3 SOS barrier slack failed')

    # Finite primal k=20 (n = 5160)
    k = 20
    primal_s = {}
    for r in range(50 * k, 130 * k):
        if r == 50 * k:
            primal_s[r] = Fraction(50 * k + 1, 4)
        elif r < 125 * k:
            primal_s[r] = Fraction(1, 2) - Fraction(1, 4 * r)
        else:
            primal_s[r] = Fraction(0)
    if sum(primal_s.values()) > 50 * k:
        raise AssertionError('Primal weight feasibility failed at k=20')
    phi_k = Fraction(0)
    pref_ts = Fraction(0)
    for r in range(50 * k, 129 * k + 1):
        pref_ts += r * primal_s[r]
        phi_k += min(Fraction(r * r, 4), pref_ts)
    ratio_k20 = Fraction(7, 48) + 2 * phi_k / (258 * k) ** 3
    if ratio_k20 != Fraction(45449829331, 274776192000):
        raise AssertionError(f'k=20 primal mismatch: {ratio_k20}')
    if not (ratio_k20 > shitov_c > Fraction(8256, 49923)):
        raise AssertionError('k=20 primal ordering failed')

    return {
        'shitov_const': shitov_c,
        'unred_num': unred_num,
        'unred_den': unred_den,
        'unred_gcd': unred_gcd,
        'typo_gcd': typo_gcd,
        'shitov_h': h,
        'primal_k20': ratio_k20,
        'primal_k20_n': g.denominator * k,
        'primal_k20_excess': ratio_k20 - shitov_c,
    }


@functools.lru_cache(maxsize=1)
def verify_lp_and_three_regime():
    """Verify coupled LP n<=40, Abel bridge, crossovers, n=1000 refutation, 684 bridge."""
    lp_table = {}
    strict_lp = []
    for n in range(4, 41):
        pf_v = pin_frankl_bound(n)
        lp_v = coupled_shitov_lp_bound(n)
        ab_v = lp_abel_bridge_bound(n)
        lp_table[n] = {'pf': pf_v, 'lp': lp_v, 'abel': ab_v}
        if lp_v > pf_v or ab_v < lp_v:
            raise AssertionError(f'LP consistency failed at n={n}')
        if lp_v < pf_v:
            strict_lp.append(n)
    if strict_lp[0] != 15 or any(n not in strict_lp for n in range(25, 41)) or 24 in strict_lp:
        raise AssertionError(f'Unexpected LP crossover: {strict_lp}')

    for n in range(25, 1102):
        if lp_abel_bridge_bound(n) >= pin_frankl_bound(n):
            raise AssertionError(f'Abel bridge failed < PF at n={n}')

    cross_l10 = scan_crossovers(szykula_lemma10_bound, pin_frankl_bound, 4, 1200)
    cross_szy = scan_crossovers(szykula_poly_bound, pin_frankl_bound, 4, 1200)
    cross_tel = scan_crossovers(telescoping_dual_bound, pin_frankl_bound, 4, 1200)
    cross_1_5 = scan_crossovers(closed_poly_1_5_bound, pin_frankl_bound, 4, 2000)
    cross_7_5 = scan_crossovers(closed_poly_7_5_bound, pin_frankl_bound, 4, 2000)

    if cross_l10[:2] != (361, 415):
        raise AssertionError(f'Szykula Lemma 10 crossover mismatch: {cross_l10}')
    if cross_szy[:2] != (724, 724):
        raise AssertionError(f'Szykula poly crossover mismatch: {cross_szy}')
    if cross_tel[:2] != (42, 58):
        raise AssertionError(f'Telescoping crossover mismatch: {cross_tel}')
    if cross_1_5[:2] != (159, 159):
        raise AssertionError(f'+1/5 poly crossover mismatch: {cross_1_5}')
    if cross_7_5[:2] != (1101, 1101):
        raise AssertionError(f'+7/5 poly crossover mismatch: {cross_7_5}')

    # Verify telescoping dual <= closed_poly_1_5_bound for 159 <= n <= 1200,
    # Szykula Lemma 10 k = floor(5n/44) <= Szykula Theorem 11 polynomial for 724 <= n <= 1200,
    # and beta_0 = ceil(n/9) + 1 feasibility across 159..2000.
    for n in range(1, 159):
        if pin_frankl_bound(n) > closed_poly_1_5_bound(n):
            raise AssertionError(f'Pin-Frankl > closed_1_5 at n={n}')
    for n in range(159, 1201):
        if telescoping_dual_bound(n) > closed_poly_1_5_bound(n):
            raise AssertionError(f'Telescoping > closed_1_5 on 159..1200 at n={n}')
    for n in range(724, 1201):
        k_tail = (5 * n) // 44
        half = n // 2
        nh = n - half
        t_nh = nh * (nh + 1) * (nh + 2) // 6
        t_n = n * (n + 1) * (n + 2) // 6
        tail = t_n - (n * (n + 1) // 2) - t_nh
        b1 = k_tail * (3 * n * n - 64 * k_tail * k_tail + 144 * k_tail + 13) // 12
        b2 = k_tail * (n - 1) + (t_nh - k_tail * (k_tail + 1) * (k_tail + 2) // 6)
        if max(b1, b2) + tail > szykula_poly_bound(n):
            raise AssertionError(f'Lemma 10 at k=floor(5n/44) > Szykula poly at n={n}')
    for n in range(159, 2001):
        b0 = (n + 8) // 9 + 1
        g0 = (125 * n) // 258
        m0 = (n - 1) // 2
        if b0 * (b0 + 1) < g0 * (m0 - g0 + 1):
            raise AssertionError(f'beta_0 = ceil(n/9)+1 infeasible at n={n}')
    min_slack_n = min(
        range(159, 843),
        key=lambda n: (((n + 8) // 9 + 1) * (((n + 8) // 9 + 1) + 1))
        - ((125 * n) // 258) * (((n - 1) // 2) - ((125 * n) // 258) + 1),
    )

    dual_1000 = ffloor(dual_upper_uncapped(1000, 200, 484))
    one_sixth_1000 = (49542 * (1000 ** 3) + 49923 * (1000 ** 2)) // 299538
    one_fifth_1000 = closed_poly_1_5_bound(1000)
    if dual_1000 != 165566213 or one_sixth_1000 != 165561374 or one_fifth_1000 != 165594707:
        raise AssertionError('n=1000 exact refutation values mismatch')
    if dual_1000 - one_sixth_1000 != 4839:
        raise AssertionError('n=1000 excess != 4839')

    return {
        'lp_table': lp_table,
        'lp_crossovers': (15, 25),
        'l10_crossovers': (361, 415),
        'szykula_poly_cross': 724,
        'tel_crossovers': (42, 58),
        'poly_1_5_cross': 159,
        'poly_7_5_cross': 1101,
        'n158_pf': pin_frankl_bound(158),
        'n158_poly': closed_poly_1_5_bound(158),
        'n159_pf': pin_frankl_bound(159),
        'n159_poly': closed_poly_1_5_bound(159),
        'dual_1000': dual_1000,
        'one_sixth_1000': one_sixth_1000,
        'one_fifth_1000': one_fifth_1000,
        'bridge_upper': 842,
        'min_slack_n': min_slack_n,
    }


@functools.lru_cache(maxsize=1)
def verify_rref_and_parity():
    """Verify Q-RREF pivot / 2^m parity bounds and C_5 collision witness."""
    eul_vals = {
        n: (
            kari_eulerian_bound(n),
            szykula26_cor20_discrete(n),
            eulerian_pivot2a_bound(n),
            eulerian_pow2_bound(n),
        )
        for n in (4, 5, 6, 7, 8, 9, 10, 16, 32, 64)
    }
    for n in range(4, 2001):
        if eulerian_pow2_bound(n) >= kari_eulerian_bound(n):
            raise AssertionError(f'Eulerian bound not < Kari at n={n}')
        if eulerian_pow2_bound(n) >= szykula26_cor20_discrete(n):
            raise AssertionError(f'Eulerian bound not < Szykula 2026 Cor. 20 at n={n}')
    for n in range(5, 2001):
        if avoiding_pivot_bound(n) >= szykula_avoiding_bound(n):
            raise AssertionError(f'Avoiding bound not < Szykula at n={n}')
    for m in range(2, 13):
        n = 1 << m
        sum_sizes = sum(range(2, n))
        if sum_sizes != ((n - 1) * n) // 2 - 1 or sum_sizes <= ((1 << (m - 1)) - 1) * n:
            raise AssertionError(f'Power-of-two sum check failed at m={m}')
    # C_5 forward-induction collision check on {0,1,2,3} & {1,2,3} avoiding q = 3
    s1 = frozenset({0, 1, 2, 3})
    s2 = frozenset({1, 2, 3})
    c5_a = (1, 1, 2, 3, 4)
    c5_b = (1, 2, 3, 4, 0)
    if frozenset(c5_a[x] for x in s1) != s2:
        raise AssertionError('C5 S1 * a != S2')
    for ch in (c5_a, c5_b):
        for s_cur in (s1, s2):
            img = frozenset(ch[x] for x in s_cur)
            if (3 not in img or len(img) < len(s_cur)) and img not in (s1, s2):
                raise AssertionError(f'C5 collision escape: {img}')
    w_len_s1 = _avoid_word_len((c5_a, c5_b), 5, s1, 3)
    w_len_s2 = _avoid_word_len((c5_a, c5_b), 5, s2, 3)
    return {
        'eul_table': eul_vals,
        'c5_s1_avoid': w_len_s1,
        'c5_s2_avoid': w_len_s2,
    }


def _avoid_word_len(trans, n, s0_set, q_avoid):
    s0 = 0
    for q in s0_set:
        s0 |= 1 << q
    fwd = build_fwd_tables(trans, n)
    vis = {s0: 0}
    dq = deque([s0])
    while dq:
        cur = dq.popleft()
        d = vis[cur]
        if not ((cur >> q_avoid) & 1):
            return d
        for tbl in fwd:
            nxt = tbl[cur]
            if nxt not in vis:
                vis[nxt] = d + 1
                dq.append(nxt)
    return -1


@functools.lru_cache(maxsize=1)
def verify_cw_and_sporadics():
    """Verify Cerny, Wielandt, and all 8 sporadic non-Cerny extremals."""
    cerny_data = {}
    for n in range(2, 10):
        a_c = tuple([1] + list(range(1, n)))
        b_c = tuple((q + 1) % n for q in range(n))
        rt_c, _ = rt_and_avoiding((a_c, b_c), n)
        if rt_c != (n - 1) ** 2:
            raise AssertionError(f'C_{n} rt mismatch: {rt_c}')
        cmax_c, emax_c = cmax_emax_profile((a_c, b_c), n)
        for k in range(2, n + 1):
            if cmax_c[k] != cmax_cerny(n, k):
                raise AssertionError(f'C_{n} c_max({k}) mismatch')
        for k in range(1, n):
            if emax_c[k] != n:
                raise AssertionError(f'C_{n} e_max({k}) mismatch')
        lam_c = corank_thresholds((a_c, b_c), n) if n <= 8 else []
        cerny_data[n] = {
            'rt': rt_c,
            'coranks': lam_c,
            'sum_cmax': sum(cmax_c.values()),
            'cmax': cmax_c,
        }
    if cerny_data[8]['coranks'] != [0, 1, 4, 7, 10, 15, 24, 49]:
        raise AssertionError(f'C_8 corank mismatch: {cerny_data[8]["coranks"]}')

    wielandt_data = {}
    for n in range(3, 10):
        a_w = tuple(list(range(1, n)) + [1])
        b_w = tuple((q + 1) % n for q in range(n))
        rt, at = rt_and_avoiding((a_w, b_w), n)
        frob = (n - 1) * n - (n - 1) - n
        if rt != frob + 2 or rt != n * n - 3 * n + 3:
            raise AssertionError(f'W_{n} rt mismatch: {rt}')
        if at != [q + 1 for q in range(n)]:
            raise AssertionError(f'W_{n} at mismatch: {at}')
        cmax_w, emax_w = cmax_emax_profile((a_w, b_w), n)
        pre_w = build_pre_tables((a_w, b_w), n)
        for k in range(2, n + 1):
            if cmax_w[k] != cmax_wielandt(n, k):
                raise AssertionError(f'W_{n} c_max({k}) mismatch')
            if cmax_cerny(n, k) - cmax_w[k] != (n // k) - 1:
                raise AssertionError(f'Gap c_max mismatch at n={n}, k={k}')
            if _exact_extension_len(pre_w, (1 << (k - 1)) - 1, k - 1) != n:
                raise AssertionError(f'W_{n} S* ext mismatch at k={k}')
        for k in range(1, n):
            if emax_w[k] != n:
                raise AssertionError(f'W_{n} e_max({k}) mismatch')
        lam_w = corank_thresholds((a_w, b_w), n)
        wielandt_data[n] = {
            'rt': rt,
            'coranks': lam_w,
            'sum_cmax': sum(cmax_w.values()),
            'cmax': cmax_w,
        }
    if wielandt_data[8]['coranks'] != [0, 1, 3, 5, 7, 11, 19, 43]:
        raise AssertionError('W_8 corank mismatch')

    sporadics_spec = (
        ('B_3', 3, ((1, 0, 0), (2, 0, 1))),
        ('T3_1', 3, ((0, 0, 2), (1, 0, 2), (2, 1, 0))),
        ('T3_2', 3, ((0, 2, 1), (1, 0, 0), (1, 0, 2))),
        ('CPR_4', 4, ((0, 2, 3, 1), (1, 0, 2, 0))),
        ('T4_1', 4, ((0, 1, 3, 2), (0, 2, 1, 1), (2, 1, 0, 3))),
        ('T4_2', 4, ((0, 1, 3, 2), (2, 3, 0, 1), (3, 2, 0, 2))),
        ('Roman_R5', 5, ((1, 0, 2, 3, 4), (2, 2, 0, 3, 4), (3, 1, 4, 0, 2))),
        ('Kari_K6', 6, ((1, 2, 0, 4, 5, 3), (0, 1, 5, 3, 2, 2))),
    )
    sporadics = {}
    for name, n_sp, trans in sporadics_spec:
        if not is_strongly_connected(trans, n_sp) or not is_synchronizing(trans, n_sp):
            raise AssertionError(f'{name} failed connectivity/sync')
        for idx in range(len(trans)):
            if is_synchronizing(trans[:idx] + trans[idx + 1:], n_sp):
                raise AssertionError(f'{name} is not irreducible')
        rt_sp, at_sp = rt_and_avoiding(trans, n_sp)
        if rt_sp != (n_sp - 1) ** 2:
            raise AssertionError(f'{name} rt != (n-1)^2')
        cmax_sp, emax_sp = cmax_emax_profile(trans, n_sp)
        lam_sp = corank_thresholds(trans, n_sp)
        sporadics[name] = {
            'n': n_sp,
            'alphabet_size': len(trans),
            'rt': rt_sp,
            'coranks': lam_sp,
            'sum_cmax': sum(cmax_sp.values()),
            'max_emax': max(emax_sp.values()),
        }
    return {'cerny': cerny_data, 'wielandt': wielandt_data, 'sporadics': sporadics}


@functools.lru_cache(maxsize=4)
def verify_binary_sc_avoiding_census(avoiding_max_n=5):
    """Complete S_n x S_2 canonical binary strongly connected avoiding census."""
    expected_counts = {2: 2, 3: 21, 4: 395, 5: 10180}
    expected_max_at = {2: 2, 3: 3, 4: 6, 5: 8}
    sc_avoid = {}
    for n in range(2, avoiding_max_n + 1):
        all_maps = list(itertools.product(range(n), repeat=n))
        is_perm = {m: len(set(m)) == n for m in all_maps}
        a_reps = _sn_map_representatives(all_maps, n)
        seen = set()
        hist = Counter()
        max_val = -1
        for a in a_reps:
            a_perm = is_perm[a]
            for b in all_maps:
                if a_perm and is_perm[b]:
                    continue
                if not is_strongly_connected((a, b), n) or not is_synchronizing((a, b), n):
                    continue
                rep = canon_sc_binary(a, b, n)
                if rep in seen:
                    continue
                seen.add(rep)
                _, at = rt_and_avoiding(rep, n)
                m_at = max(at)
                hist[m_at] += 1
                if m_at > max_val:
                    max_val = m_at
        if len(seen) != expected_counts[n] or max_val != expected_max_at[n]:
            raise AssertionError(f'SC avoiding mismatch at n={n}')
        sc_avoid[n] = {
            'classes': len(seen),
            'max_at': max_val,
            'hist': dict(sorted(hist.items())),
        }
    # Ternary n=3 avoiding witness
    tern3 = ((1, 0, 0), (0, 2, 1), (0, 1, 0))
    rt_t3, at_t3 = rt_and_avoiding(tern3, 3)
    if rt_t3 != 3 or max(at_t3) != 4:
        raise AssertionError('Ternary n=3 witness mismatch')
    return {'sc_avoiding': sc_avoid, 'tern3_rt': rt_t3, 'tern3_max_at': max(at_t3)}


@functools.lru_cache(maxsize=4)
def verify_binary_eulerian_census(eulerian_max_n=6):
    """Complete S_n x S_2 canonical binary Eulerian synchronizing census."""
    expected_counts = {3: 5, 4: 34, 5: 379, 6: 4129, 7: 59273}
    expected_max_rt = {3: 2, 4: 5, 5: 10, 6: 14, 7: 22}
    out = {}
    for n in range(3, eulerian_max_n + 1):
        valid_a = []
        counts = [0] * n
        cur_a = [0] * n

        def gen_a(pos):
            if pos == n:
                if 2 in counts:
                    valid_a.append(tuple(cur_a))
                return
            for val in range(n):
                if counts[val] < 2:
                    counts[val] += 1
                    cur_a[pos] = val
                    gen_a(pos + 1)
                    counts[val] -= 1

        gen_a(0)
        a_reps = _sn_map_representatives(valid_a, n)
        seen = set()
        rt_hist = Counter()
        max_at_eul = -1
        full = (1 << n) - 1
        for a in a_reps:
            ind_a = [0] * n
            for v in a:
                ind_a[v] += 1
            req = [2 - ind_a[q] for q in range(n)]
            b_list = []
            cur_b = [0] * n

            def gen_b(pos):
                if pos == n:
                    b_list.append(tuple(cur_b))
                    return
                for val in range(n):
                    if req[val] > 0:
                        req[val] -= 1
                        cur_b[pos] = val
                        gen_b(pos + 1)
                        req[val] += 1

            gen_b(0)
            for b in b_list:
                vis0 = 1
                stk = [0]
                while stk:
                    u = stk.pop()
                    for nxt in (a[u], b[u]):
                        bit = 1 << nxt
                        if not (vis0 & bit):
                            vis0 |= bit
                            stk.append(nxt)
                if vis0 != full or not is_synchronizing((a, b), n):
                    continue
                rep = canon_sc_binary(a, b, n)
                if rep in seen:
                    continue
                seen.add(rep)
                rt, at = rt_and_avoiding(rep, n)
                rt_hist[rt] += 1
                m_at = max(at)
                if m_at > max_at_eul:
                    max_at_eul = m_at
        max_rt = max(rt_hist)
        expected_eul_at = {3: 2, 4: 3, 5: 4, 6: 5}
        if len(seen) != expected_counts[n] or max_rt != expected_max_rt[n] or max_at_eul != expected_eul_at[n]:
            raise AssertionError(
                f'Eulerian census mismatch at n={n}: count={len(seen)}, max_rt={max_rt}, max_at={max_at_eul}'
            )
        out[n] = {
            'classes': len(seen),
            'max_rt': max_rt,
            'max_at': max_at_eul,
            'extremals': rt_hist[max_rt],
            'rt_hist': dict(sorted(rt_hist.items())),
        }

    # Explicit Martyugin n=7 binary Eulerian witness
    eul7 = ((0, 2, 1, 0, 4, 6, 5), (1, 3, 4, 5, 2, 3, 6))
    rt7, _ = rt_and_avoiding(eul7, 7)
    if rt7 != 22 or not is_strongly_connected(eul7, 7):
        raise AssertionError('Martyugin n=7 witness mismatch')
    out['martyugin7_rt'] = rt7
    return out


@functools.lru_cache(maxsize=1)
def verify_arbitrary_spectra_and_general_binary():
    """Classify general binary n=2..5 (A230401), n=3 orbits, n=4 arbitrary rt>=8."""
    # 1. General binary synchronizing spectrum n=2..5
    bin_gen = {}
    exp_lab = {2: 6, 3: 94, 4: 2185, 5: 68227}
    exp_unlab = {2: 4, 3: 51, 4: 1115, 5: 34265}
    for n in range(2, 6):
        perms = list(itertools.permutations(range(n)))
        inv_perms = []
        for perm in perms:
            inv = [0] * n
            for i, p_val in enumerate(perm):
                inv[p_val] = i
            inv_perms.append((perm, tuple(inv)))
        all_maps = list(itertools.product(range(n), repeat=n))
        map_idx = {f: i for i, f in enumerate(all_maps)}
        mask_tbls = build_fwd_tables(all_maps, n)
        conj = [
            [map_idx[tuple(perm[f[inv[s]]] for s in range(n))] for f in all_maps]
            for perm, inv in inv_perms
        ]
        a_orbits = {}
        orb_min_of = [0] * len(all_maps)
        min_pis_of = [[] for _ in range(len(all_maps))]
        for fi in range(len(all_maps)):
            orb_min = min(conj[pi][fi] for pi in range(len(perms)))
            orb_min_of[fi] = orb_min
            min_pis_of[fi] = [
                pi for pi in range(len(perms)) if conj[pi][fi] == orb_min
            ]
            if orb_min == fi:
                a_orbits[fi] = min_pis_of[fi]

        lab_count = 0
        seen_unlab = set()
        rt_hist = Counter()
        for a_rep, stab in a_orbits.items():
            vis_b = bytearray(len(all_maps))
            for bi in range(len(all_maps)):
                if vis_b[bi]:
                    continue
                b_orb = [conj[pi][bi] for pi in stab]
                for x in b_orb:
                    vis_b[x] = 1
                b_rep = min(b_orb)
                rt = rt_bfs_table(n, (mask_tbls[a_rep], mask_tbls[b_rep]))
                if rt < 0:
                    continue
                lab_count += 1
                m1_pair = (a_rep, b_rep)
                mb = orb_min_of[b_rep]
                if a_rep < mb:
                    unlab = m1_pair
                else:
                    m2_pair = (
                        mb,
                        min(conj[pi][a_rep] for pi in min_pis_of[b_rep]),
                    )
                    unlab = min(m1_pair, m2_pair)
                if unlab not in seen_unlab:
                    seen_unlab.add(unlab)
                    rt_hist[rt] += 1
        if lab_count != exp_lab[n] or len(seen_unlab) != exp_unlab[n]:
            raise AssertionError(f'Binary spectrum mismatch at n={n}')
        bin_gen[n] = {
            'sn_labeled': lab_count,
            'sn_s2_unlabeled': len(seen_unlab),
            'max_rt': max(rt_hist),
        }

    # 2. n=3 arbitrary reduced action-set orbits (11,193,343)
    perms3 = list(itertools.permutations(range(3)))
    inv3 = [[p.index(s) for s in range(3)] for p in perms3]
    id3 = (0, 1, 2)
    non_id3 = [f for f in itertools.product(range(3), repeat=3) if f != id3]
    idx3 = {f: i for i, f in enumerate(non_id3)}
    tbl3 = build_fwd_tables(non_id3, 3)

    def burnside3(indices):
        tot = 0
        for pi in range(6):
            vis = set()
            cyc = 0
            for i in indices:
                if i not in vis:
                    cyc += 1
                    cur = i
                    while cur not in vis:
                        vis.add(cur)
                        cf = tuple(
                            perms3[pi][non_id3[cur][inv3[pi][s]]]
                            for s in range(3)
                        )
                        cur = idx3[cf]
            tot += (1 << cyc) - 1
        return tot // 6

    tot3 = burnside3(list(range(26)))
    no_const = [i for i, f in enumerate(non_id3) if len(set(f)) > 1]
    no_const3 = burnside3(no_const)
    rt1_3 = tot3 - no_const3
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    nonsync3 = set()
    for r in range(1, 4):
        for u_sub in itertools.combinations(pairs3, r):
            u_set = set(u_sub)
            m_u = [
                i for i in no_const
                if all(
                    non_id3[i][p] != non_id3[i][q]
                    and tuple(sorted((non_id3[i][p], non_id3[i][q]))) in u_set
                    for p, q in u_sub
                )
            ]
            for sz in range(1, len(m_u) + 1):
                for comb in itertools.combinations(m_u, sz):
                    canon = min(
                        tuple(sorted(
                            idx3[tuple(
                                perms3[pi][non_id3[i][inv3[pi][s]]]
                                for s in range(3)
                            )]
                            for i in comb
                        ))
                        for pi in range(6)
                    )
                    nonsync3.add(canon)
    good1 = [i for i in no_const if rt_bfs_table(3, [tbl3[i]]) in (-1, 3, 4)]
    adj3 = {i: set() for i in good1}
    for pos, i in enumerate(good1):
        for j in good1[pos + 1:]:
            r2 = rt_bfs_table(3, [tbl3[i], tbl3[j]])
            if r2 == -1 or r2 >= 3:
                adj3[i].add(j)
                adj3[j].add(i)
    seen_hi = set()
    hi_hist = Counter()

    def bt3(curr, cand):
        if curr:
            canon = min(
                tuple(sorted(
                    idx3[tuple(
                        perms3[pi][non_id3[i][inv3[pi][s]]] for s in range(3)
                    )]
                    for i in curr
                ))
                for pi in range(6)
            )
            if canon not in seen_hi:
                seen_hi.add(canon)
                rt = rt_bfs_table(3, [tbl3[i] for i in canon])
                if rt >= 3:
                    hi_hist[rt] += 1
        for pos, u in enumerate(cand):
            bt3(curr + [u], [v for v in cand[pos + 1:] if v in adj3[u]])

    bt3([], good1)
    rt2_3 = no_const3 - len(nonsync3) - hi_hist[3] - hi_hist[4]
    if (tot3, len(nonsync3), rt1_3, rt2_3, hi_hist[3], hi_hist[4]) != (
        11193343, 44, 9793024, 1399900, 360, 15
    ):
        raise AssertionError('n=3 arbitrary orbit classification mismatch')

    # 3. n=4 arbitrary reduced extremals rt >= 8
    pairs4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    p4_idx = {p: i for i, p in enumerate(pairs4)}

    def pair_reach4(letters):
        reach = 0
        rev = [[] for _ in range(6)]
        q = deque()
        for i, (u, v) in enumerate(pairs4):
            for f in letters:
                fu, fv = f[u], f[v]
                if fu == fv:
                    if not ((reach >> i) & 1):
                        reach |= 1 << i
                        q.append(i)
                else:
                    tgt = p4_idx[(fu, fv) if fu < fv else (fv, fu)]
                    rev[tgt].append(i)
        while q:
            cur = q.popleft()
            for prv in rev[cur]:
                if not ((reach >> prv) & 1):
                    reach |= 1 << prv
                    q.append(prv)
        return reach

    perms4 = list(itertools.permutations(range(4)))
    inv4 = [[p.index(s) for s in range(4)] for p in perms4]
    id4 = (0, 1, 2, 3)
    maps4 = sorted(
        f for f in itertools.product(range(4), repeat=4)
        if len(set(f)) >= 3 and f != id4
    )
    m4_idx = {f: i for i, f in enumerate(maps4)}
    tbl4 = build_fwd_tables(maps4, 4)
    conj4 = [
        [
            m4_idx[tuple(perms4[pi][maps4[i][inv4[pi][s]]] for s in range(4))]
            for i in range(len(maps4))
        ]
        for pi in range(24)
    ]
    p_img4 = [
        [
            -1 if f[u] == f[v] else p4_idx[(f[u], f[v]) if f[u] < f[v] else (f[v], f[u])]
            for u, v in pairs4
        ]
        for f in maps4
    ]
    adj8 = [set() for _ in range(len(maps4))]
    for i in range(len(maps4)):
        for j in range(i + 1, len(maps4)):
            r2 = rt_bfs_table(4, [tbl4[i], tbl4[j]])
            if r2 == -1 or r2 >= 8:
                adj8[i].add(j)
                adj8[j].add(i)

    seen_s4 = set()
    cores8 = set()

    def search4(curr):
        c_set = min(tuple(sorted(conj4[pi][i] for i in curr)) for pi in range(24))
        if c_set in seen_s4:
            return
        seen_s4.add(c_set)
        rm = pair_reach4([maps4[x] for x in c_set])
        if rm == 63:
            rt = rt_bfs_table(4, [tbl4[i] for i in c_set])
            if rt >= 8 and all(
                pair_reach4([maps4[x] for x in c_set if x != y]) != 63
                for y in c_set
            ):
                cores8.add((rt, c_set))
            return
        cand = set(range(len(maps4)))
        for x in c_set:
            cand &= adj8[x]
        for u in sorted(cand):
            if any(
                not ((rm >> pid) & 1) and (p_img4[u][pid] == -1 or ((rm >> p_img4[u][pid]) & 1))
                for pid in range(6)
            ):
                search4(list(c_set) + [u])

    for rep in sorted({min(conj4[pi][i] for pi in range(24)) for i, f in enumerate(maps4) if len(set(f)) == 3}):
        search4([rep])

    reduced4 = {}
    for _, core in sorted(cores8):
        comp = [
            g for g in range(len(maps4))
            if g not in core and rt_bfs_table(4, [tbl4[x] for x in core] + [tbl4[g]]) >= 8
        ]
        for sz in range(len(comp) + 1):
            for extra in itertools.combinations(comp, sz):
                fs = list(core) + list(extra)
                rt = rt_bfs_table(4, [tbl4[x] for x in fs])
                if rt >= 8:
                    reduced4[min(tuple(sorted(conj4[pi][i] for i in fs)) for pi in range(24))] = rt
    h4 = Counter(reduced4.values())
    by_alpha4_rt9 = Counter(len(k) for k, rt in reduced4.items() if rt == 9)
    irr9 = sum(1 for rt, _ in cores8 if rt == 9)
    irr8 = sum(1 for rt, _ in cores8 if rt == 8)
    irr3_4 = sum(
        1 for canon, rt in
        ((canon, rt_bfs_table(3, [tbl3[i] for i in canon])) for canon in seen_hi)
        if rt == 4 and all(
            rt_bfs_table(3, [tbl3[i] for i in canon if i != rem]) != 4
            for rem in canon
        )
    )
    if (h4[9], h4[8], irr9, irr8, irr3_4) != (12, 447, 4, 26, 4):
        raise AssertionError(f'n=4/n=3 arbitrary extremal mismatch: {(h4[9], h4[8], irr9, irr8, irr3_4)}')

    return {
        'binary_general': bin_gen,
        'n3_orbits': {'total': tot3, 'nonsync': len(nonsync3), 'sync': tot3 - len(nonsync3), 'rt1': rt1_3, 'rt2': rt2_3, 'rt3': hi_hist[3], 'rt4': hi_hist[4], 'irr4': irr3_4},
        'n4_arbitrary': {'rt9': h4[9], 'rt8': h4[8], 'irr9': irr9, 'irr8': irr8, 'rt9_by_alpha': dict(sorted(by_alpha4_rt9.items()))},
    }


@functools.lru_cache(maxsize=4)
def verify_sinks_and_subclasses(sink_max_n=5):
    """Verify Rystsov sink family, binary sink n<=5 census, circular/monotonic."""
    rystsov = {}
    for n in range(2, 11):
        letters = []
        a1 = list(range(n))
        a1[1] = 0
        letters.append(tuple(a1))
        for i in range(2, n):
            ai = list(range(n))
            ai[i - 1], ai[i] = i, i - 1
            letters.append(tuple(ai))
        rt_r, _ = rt_and_avoiding(letters, n)
        if rt_r != n * (n - 1) // 2:
            raise AssertionError(f'Rystsov n={n} mismatch')
        rystsov[n] = rt_r

    binary_sink = {}
    for n in range(2, sink_max_n + 1):
        maps = [(0,) + rest for rest in itertools.product(range(n), repeat=n - 1)]
        invs = []
        for p in itertools.permutations(range(1, n)):
            pf = (0,) + p
            inv = [0] * n
            for i, pv in enumerate(pf):
                inv[pv] = i
            invs.append((pf, inv))
        a_reps = sorted({
            min(tuple(inv[a[pf[i]]] for i in range(n)) for pf, inv in invs)
            for a in maps
        })
        mx = 0
        for a in a_reps:
            for b in maps:
                if not is_synchronizing((a, b), n):
                    continue
                rt_b, _ = rt_and_avoiding((a, b), n)
                if rt_b > mx:
                    mx = rt_b
        binary_sink[n] = mx
    if binary_sink != {2: 1, 3: 3, 4: 6, 5: 9}:
        raise AssertionError(f'Binary sink census mismatch: {binary_sink}')

    sink6 = ((0, 0, 1, 4, 5, 3), (0, 3, 3, 2, 5, 4))
    rt_s6, _ = rt_and_avoiding(sink6, 6)
    if rt_s6 != 13:
        raise AssertionError('Binary sink n=6 witness mismatch')

    for n in range(2, 11):
        ca = tuple([1] + list(range(1, n)))
        cb = tuple(list(range(1, n)) + [0])
        ma = tuple([0] + list(range(n - 1)))
        if rt_and_avoiding((ca, cb), n)[0] != (n - 1) ** 2:
            raise AssertionError(f'Circular n={n} mismatch')
        if rt_and_avoiding((ma,), n)[0] != n - 1:
            raise AssertionError(f'Monotonic n={n} mismatch')

    return {'rystsov': rystsov, 'binary_sink': binary_sink, 'sink6_rt': rt_s6}


def run_all_certificates(eulerian_max_n=6, avoiding_max_n=5, sink_max_n=5):
    """Run every exact verification module and return combined dict."""
    c_sos = verify_cubic_sos_and_primal()
    c_lp = verify_lp_and_three_regime()
    c_rref = verify_rref_and_parity()
    c_cw = verify_cw_and_sporadics()
    c_av = verify_binary_sc_avoiding_census(avoiding_max_n=avoiding_max_n)
    c_eu = verify_binary_eulerian_census(eulerian_max_n=eulerian_max_n)
    c_sp = verify_arbitrary_spectra_and_general_binary()
    c_sk = verify_sinks_and_subclasses(sink_max_n=sink_max_n)
    return {
        'cubic_sos': c_sos,
        'lp_three_regime': c_lp,
        'rref_parity': c_rref,
        'cw_sporadics': c_cw,
        'sc_avoiding': c_av,
        'eulerian': c_eu,
        'spectra': c_sp,
        'sinks': c_sk,
    }


def format_receipt(res, eulerian_max_n=6):
    """Render deterministic human-readable verification summary."""
    lp = res['lp_three_regime']
    eu = res['eulerian']
    av = res['sc_avoiding']
    sp = res['spectra']
    sk = res['sinks']
    lines = [
        '=== Cerny Synchronizing Automata Deterministic Certificates ===',
        f'shitov_const: {fstr(res["cubic_sos"]["shitov_const"])}',
        f'primal_k20: {fstr(res["cubic_sos"]["primal_k20"])}',
        f'lp_crossovers: first={lp["lp_crossovers"][0]} perm={lp["lp_crossovers"][1]}',
        f'lemma10_crossovers: first={lp["l10_crossovers"][0]} perm={lp["l10_crossovers"][1]}',
        f'telescoping_crossovers: first={lp["tel_crossovers"][0]} perm={lp["tel_crossovers"][1]}',
        f'poly_crossovers: szykula={lp["szykula_poly_cross"]} closed_1_5={lp["poly_1_5_cross"]} closed_7_5={lp["poly_7_5_cross"]}',
        f'n158_pf_lt_poly: {lp["n158_pf"]} < {lp["n158_poly"]}',
        f'n159_poly_lt_pf: {lp["n159_poly"]} < {lp["n159_pf"]}',
        f'n1000_uncapped_dual: {lp["dual_1000"]} > one_sixth {lp["one_sixth_1000"]} (+{lp["dual_1000"] - lp["one_sixth_1000"]})',
        f'sc_avoiding_n2_5: {[av["sc_avoiding"][n]["classes"] for n in (2, 3, 4, 5)]} max_at={[av["sc_avoiding"][n]["max_at"] for n in (2, 3, 4, 5)]}',
        f'binary_eulerian_n3_{eulerian_max_n}: {[eu[n]["classes"] for n in range(3, eulerian_max_n + 1)]} max_rt={[eu[n]["max_rt"] for n in range(3, eulerian_max_n + 1)]}',
        f'binary_general_n2_5_sn_s2: {[sp["binary_general"][n]["sn_s2_unlabeled"] for n in (2, 3, 4, 5)]}',
        f'binary_general_n2_5_sn: {[sp["binary_general"][n]["sn_labeled"] for n in (2, 3, 4, 5)]}',
        f'n3_arbitrary_orbits: {sp["n3_orbits"]["total"]} ({sp["n3_orbits"]["nonsync"]} nonsync, {sp["n3_orbits"]["sync"]} sync)',
        f'n4_arbitrary_rt9_rt8_cores: rt9={sp["n4_arbitrary"]["rt9"]} (irr={sp["n4_arbitrary"]["irr9"]}), rt8={sp["n4_arbitrary"]["rt8"]} (irr={sp["n4_arbitrary"]["irr8"]})',
        f'binary_sink_n2_5_max_rt: {[sk["binary_sink"][n] for n in (2, 3, 4, 5)]} sink6_rt={sk["sink6_rt"]}',
        'ALL CERNY CERTIFICATES PASS',
    ]
    return '\n'.join(lines) + '\n'


def build_parser():
    """Build CLI parser with paired short and long flags."""
    p = argparse.ArgumentParser(
        description='Verify Cerny synchronizing automata deterministic certificates.'
    )
    p.add_argument(
        '-e', '--eulerian-max-n', type=int, default=6,
        help='Maximum state count n for exhaustive binary Eulerian census (default: 6).',
    )
    p.add_argument(
        '-a', '--avoiding-max-n', type=int, default=5,
        help='Maximum state count n for binary strongly connected avoiding census (default: 5).',
    )
    p.add_argument(
        '-s', '--sink-max-n', type=int, default=5,
        help='Maximum state count n for binary sink census (default: 5).',
    )
    p.add_argument(
        '-o', '--out', default='',
        help='Optional path to write deterministic verification receipt text.',
    )
    p.add_argument(
        '-j', '--json', action='store_true',
        help='Emit JSON summary instead of line receipt.',
    )
    return p


def main(argv=None):
    args = build_parser().parse_args(argv)
    res = run_all_certificates(
        eulerian_max_n=args.eulerian_max_n,
        avoiding_max_n=args.avoiding_max_n,
        sink_max_n=args.sink_max_n,
    )
    if args.json:
        def _conv(obj):
            if isinstance(obj, Fraction):
                return fstr(obj)
            raise TypeError(type(obj))
        text = json.dumps(res, indent=2, default=_conv, sort_keys=True) + '\n'
    else:
        text = format_receipt(res, eulerian_max_n=args.eulerian_max_n)
    if args.out:
        pathlib.Path(args.out).write_text(text, encoding='utf-8')
    sys.stdout.write(text)
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
