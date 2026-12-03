/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic

/-!
# Primal–Dual SOS Barrier Identities and Rational Primal Family for $\frac{8257}{49923}$

Proves unconditionally over `ℚ` the exact rational SOS barrier identities and feasible primal
sequence underlying Shitov's asymptotic cubic constant $\frac{8257}{49923}$ (the formal
ingredients for the companion paper's corank-gap LP saddle argument):

- **Exact constant & transposed-numerator check**:
  $\frac{7}{48} + \frac{2 \cdot 15625}{1597536} = \frac{132112}{798768} = \frac{8257}{49923}$
  (`shitovConst_eq_display_B`, `shitovConst_eq_unreduced`) and separation from the transposed
  fraction $\frac{132121}{798768} \ne \frac{8257}{49923}$ (`charter_typo_ne_shitovConst`).
- **Cubic envelope SOS optimality**:
  $F(x, \frac{125}{258}) - \frac{8257}{49923} = -\frac{1}{6}(x - \frac{25}{129})^2(x + \frac{50}{129}) \le 0$
  for all $x \ge 0$, with unique maximizer $x_0 = \frac{25}{129}$
  (`cubicEnvelope_sos_identity`, `cubicEnvelope_le_shitovConst`, `cubicEnvelope_eq_shitovConst_iff`).
- **Multi-step Szykuła Lemma 3 SOS barrier**: on the scaled primal saddle profile at $x_0 = \frac{25}{129}$,
  for all $y \in [x_0, g]$ and $z \in [0, x_0]$,
  $G(z) - \frac{y^2}{2} = 2(z - u)^2 + 2(x_0 - u) y \ge 0$ on $[x_0/4, x_0]$
  (with $u = \frac{2y - x_0}{4}$) and $G(z) > \frac{y^2}{2}$ strictly on $[0, x_0)$
  (`lemma3_upper_sos_identity`, `lemma3_barrier_all_z`).
- **Explicit feasible finite-$n$ primal family (`n = 258 k`, `k ≥ 1`)**: constructs the exact
  feasible rational vector $s$ (`primalS_nonneg`, `primalS_sum_le_rho`), derives its closed-form
  cubic objective (`primalPhi_closed_form`, `primalCubicRatio_closed_form`), certifies `n = 5160`
  (`k = 20`) achieves $\frac{45449829331}{274776192000} > \frac{8256}{49923}$ (`primalCubicRatio_k20`),
  and proves strict excess plus arbitrary rational approximation (`primalCubicRatio_approaches_shitovConst`).
-/

@[expose] public section

namespace CernyAutomata

theorem shitovConst_eq_display_B :
    (7 : ℚ) / 48 + 2 * 15625 / 1597536 = shitovConst := by
  unfold shitovConst
  norm_num

theorem shitovConst_eq_unreduced :
    (132112 : ℚ) / 798768 = shitovConst := by
  unfold shitovConst
  norm_num

theorem shitovH_eq :
    shitovH = 125 / 16641 := by
  unfold shitovH shitovG
  norm_num

/-- Separation from the transposed numerator `132121 / 798768`. -/
theorem charter_typo_ne_shitovConst :
    (132121 : ℚ) / 798768 ≠ shitovConst := by
  unfold shitovConst
  norm_num

theorem shitov_gcd_unreduced :
    Nat.gcd 132112 798768 = 16 ∧ Nat.gcd 132121 798768 = 1 := by
  decide

/-! ### Exact Cubic Envelope SOS Identity -/

/-- Exact algebraic Sum-of-Squares factorization of the cubic envelope at $g = \frac{125}{258}$. -/
theorem cubicEnvelope_sos_identity (x : ℚ) :
    cubicEnvelope x shitovG - shitovConst =
      -(1 / 6) * (x - shitovX0) ^ 2 * (x + 50 / 129) := by
  unfold cubicEnvelope shitovG shitovX0 shitovConst
  ring

/-- Global optimality of $\frac{8257}{49923}$ on $x \ge 0$. -/
theorem cubicEnvelope_le_shitovConst {x : ℚ} (hx : 0 ≤ x) :
    cubicEnvelope x shitovG ≤ shitovConst := by
  have h := cubicEnvelope_sos_identity x
  have hsq : 0 ≤ (x - shitovX0) ^ 2 := sq_nonneg _
  have hpos : 0 ≤ x + 50 / 129 := by linarith
  have hprod : 0 ≤ (1 / 6 : ℚ) * (x - shitovX0) ^ 2 * (x + 50 / 129) := by positivity
  linarith

/-- Unique attainment of $\frac{8257}{49923}$ at $x = x_0 = \frac{25}{129}$ on $x \ge 0$. -/
theorem cubicEnvelope_eq_shitovConst_iff {x : ℚ} (hx : 0 ≤ x) :
    cubicEnvelope x shitovG = shitovConst ↔ x = shitovX0 := by
  constructor
  · intro heq
    have h := cubicEnvelope_sos_identity x
    have hzero : (x - shitovX0) ^ 2 * (x + 50 / 129) = 0 := by linarith
    have hne : x + 50 / 129 ≠ 0 := by linarith
    rcases mul_eq_zero.mp hzero with hsq | hlin
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact absurd hlin hne
  · rintro rfl
    have h := cubicEnvelope_sos_identity shitovX0
    linarith

/-! ### Exact $p$-Step Szykuła Lemma 3 SOS Barrier -/

/-- Lower linear branch $G_{\mathrm{lo}}(y, z)$ of the $p$-step Lemma 3 bound on $[0, x_0 / 4)$. -/
def lemma3Lower (y z : ℚ) : ℚ :=
  2 * shitovX0 * z + 2 * (shitovX0 - z) * y

/-- Exact Sum-of-Squares identity on the upper branch $z \in [x_0/4, x_0]$ with $u = \frac{2y - x_0}{4}$. -/
theorem lemma3_upper_sos_identity (y z : ℚ) :
    let u := (2 * y - shitovX0) / 4
    lemma3Upper y z - y ^ 2 / 2 = 2 * (z - u) ^ 2 + 2 * (shitovX0 - u) * y := by
  dsimp only [lemma3Upper]
  ring

/-- Non-negativity (and strict positivity for $z < x_0$) of the $p$-step Lemma 3 slack on $[x_0/4, x_0]$. -/
theorem lemma3_upper_ge_half_sq {y z : ℚ}
    (hy1 : shitovX0 ≤ y) (hy2 : y ≤ shitovG) :
    y ^ 2 / 2 ≤ lemma3Upper y z ∧ (z < shitovX0 → y ^ 2 / 2 < lemma3Upper y z) := by
  have hsos := lemma3_upper_sos_identity y z
  dsimp only at hsos
  set u := (2 * y - shitovX0) / 4 with hu_def
  have hx0_pos : (0 : ℚ) < shitovX0 := by unfold shitovX0; norm_num
  have hy_pos : 0 < y := lt_of_lt_of_le hx0_pos hy1
  have hu_le : u ≤ shitovX0 := by
    have h2g : 2 * shitovG = 5 * shitovX0 := by unfold shitovG shitovX0; norm_num
    linarith
  have hterm1 : 0 ≤ 2 * (z - u) ^ 2 := by positivity
  have hterm2 : 0 ≤ 2 * (shitovX0 - u) * y := by nlinarith
  constructor
  · linarith
  · intro hzlt
    by_cases hyeq : y = shitovG
    · have hueq : u = shitovX0 := by
        subst hyeq; unfold u shitovG shitovX0; norm_num
      have hsqpos : 0 < (z - u) ^ 2 := by
        rw [hueq]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hzlt))
      linarith
    · have hylt : y < shitovG := lt_of_le_of_ne hy2 hyeq
      have hult : u < shitovX0 := by
        have h2g : 2 * shitovG = 5 * shitovX0 := by unfold shitovG shitovX0; norm_num
        linarith
      have hpos2 : 0 < 2 * (shitovX0 - u) * y := by nlinarith
      linarith

/-- Strict positivity of the $p$-step Lemma 3 slack on the linear branch $z \in [0, x_0/4]$. -/
theorem lemma3_lower_gt_half_sq {y z : ℚ}
    (hy1 : shitovX0 ≤ y) (hy2 : y ≤ shitovG) (hz2 : z ≤ shitovX0 / 4) :
    y ^ 2 / 2 < lemma3Lower y z := by
  have hid : lemma3Lower y z - y ^ 2 / 2 =
      2 * (y - shitovX0) * (shitovX0 / 4 - z) +
        (3 * shitovX0 * y + shitovX0 ^ 2 - y ^ 2) / 2 := by
    unfold lemma3Lower
    ring
  have h1 : 0 ≤ 2 * (y - shitovX0) * (shitovX0 / 4 - z) := by nlinarith
  have h2 : 0 < 3 * shitovX0 * y + shitovX0 ^ 2 - y ^ 2 := by
    unfold shitovX0 shitovG at *
    nlinarith
  linarith

/-- Complete $p$-step Lemma 3 barrier across all $z \in [0, x_0]$ and $y \in [x_0, g]$. -/
theorem lemma3_barrier_all_z {y z : ℚ}
    (hy1 : shitovX0 ≤ y) (hy2 : y ≤ shitovG) :
    y ^ 2 / 2 ≤ lemma3Bound y z ∧ (z < shitovX0 → y ^ 2 / 2 < lemma3Bound y z) := by
  unfold lemma3Bound primalLam
  split_ifs with hlt
  · have hstrict : y ^ 2 / 2 < lemma3Lower y z := lemma3_lower_gt_half_sq hy1 hy2 (le_of_lt hlt)
    exact ⟨le_of_lt hstrict, fun _ => hstrict⟩
  · exact lemma3_upper_ge_half_sq hy1 hy2

/-! ### Explicit Finite-$n$ Primal Feasible Family (`n = 258 k`, `k ≥ 1`) -/

lemma primalS_nonneg (k r : ℕ) : 0 ≤ primalS k r := by
  unfold primalS
  split_ifs with h1 h2
  · positivity
  · have hr1 : (1 : ℚ) ≤ (r : ℚ) := by
      have : 1 ≤ r := by omega
      exact_mod_cast this
    have h4 : 1 / (4 * (r : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  · exact le_rfl

/-- Primal feasibility $\sum_{r = \rho}^{\gamma - 1} s_r \le \rho$ for every scale $k \ge 1$. -/
theorem primalS_sum_le_rho (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Ico (50 * k) (125 * k), primalS k r ≤ (50 * k : ℚ) := by
  have hsplit : Finset.Ico (50 * k) (125 * k) =
      insert (50 * k) (Finset.Ico (50 * k + 1) (125 * k)) := by
    ext r
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hnotmem : 50 * k ∉ Finset.Ico (50 * k + 1) (125 * k) := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have h0 : primalS k (50 * k) = ((50 * k : ℚ) + 1) / 4 := by
    simp [primalS]
  have hrest : ∑ r ∈ Finset.Ico (50 * k + 1) (125 * k), primalS k r ≤
      ∑ _r ∈ Finset.Ico (50 * k + 1) (125 * k), (1 / 2 : ℚ) := by
    refine Finset.sum_le_sum fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    have hne : r ≠ 50 * k := by omega
    have hlt : 50 * k < r ∧ r < 125 * k := ⟨by omega, hr.2⟩
    simp only [primalS, hne, ↓reduceIte, hlt, and_self]
    have hpos : (0 : ℚ) ≤ 1 / (4 * (r : ℚ)) := by positivity
    linarith
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hrest
  have hcard : ((125 * k - (50 * k + 1) : ℕ) : ℚ) = 75 * (k : ℚ) - 1 := by
    have : 50 * k + 1 ≤ 125 * k := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  rw [hcard] at hrest
  linarith

/-- Exact telescoping closed form of the weighted prefix sum `primalPrefixTS k r` on $[50k, 125k - 1]$. -/
lemma primalPrefixTS_lt_gamma (k : ℕ) (_hk : 1 ≤ k) (r : ℕ)
    (hr1 : 50 * k ≤ r) (hr2 : r < 125 * k) :
    primalPrefixTS k r = (r : ℚ) ^ 2 / 4 + (50 * k : ℚ) / 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr1
  induction d with
  | zero =>
    simp only [add_zero, primalPrefixTS, Finset.Icc_self, Finset.sum_singleton, primalS, ↓reduceIte]
    push_cast
    ring
  | succ d ih =>
    have hstep : Finset.Icc (50 * k) (50 * k + (d + 1)) =
        insert (50 * k + (d + 1)) (Finset.Icc (50 * k) (50 * k + d)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : 50 * k + (d + 1) ∉ Finset.Icc (50 * k) (50 * k + d) := by
      simp only [Finset.mem_Icc]
      omega
    unfold primalPrefixTS
    rw [hstep, Finset.sum_insert hnotmem]
    have hprev := ih (by omega) (by omega)
    unfold primalPrefixTS at hprev
    rw [hprev]
    have hcond : 50 * k < 50 * k + (d + 1) ∧ 50 * k + (d + 1) < 125 * k := ⟨by omega, hr2⟩
    have hval : primalS k (50 * k + (d + 1)) =
        1 / 2 - 1 / (4 * ((50 * k + (d + 1) : ℕ) : ℚ)) := by
      simp [primalS, hcond]
    rw [hval]
    have hpos : ((50 * k + (d + 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < 50 * k + (d + 1) := by omega
      exact_mod_cast Nat.ne_of_gt this
    field_simp [hpos]
    push_cast
    ring

/-- On the plateau $r \ge 125 k$, `primalPrefixTS k r` is constant at its $r = 125k - 1$ value. -/
lemma primalPrefixTS_ge_gamma (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : 125 * k ≤ r) :
    primalPrefixTS k r = (125 * (k : ℚ) - 1) ^ 2 / 4 + (50 * k : ℚ) / 4 := by
  have hEq : primalPrefixTS k r = primalPrefixTS k (125 * k - 1) := by
    unfold primalPrefixTS
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) ?_
    intro t ht hnot
    rw [Finset.mem_Icc] at ht hnot
    have htge : 125 * k ≤ t := by omega
    have hne : t ≠ 50 * k := by omega
    have hnotlt : ¬ (50 * k < t ∧ t < 125 * k) := by omega
    simp [primalS, hne, hnotlt]
  rw [hEq, primalPrefixTS_lt_gamma k hk (125 * k - 1) (by omega) (by omega)]
  have hcast : ((125 * k - 1 : ℕ) : ℚ) = 125 * (k : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hcast]

/-- Exact sum of squares $\sum_{r = 0}^{N - 1} r^2 = \frac{N(N - 1)(2N - 1)}{6}$ in `ℚ`. -/
lemma sum_range_sq_rat (N : ℕ) :
    ∑ r ∈ Finset.range N, (r : ℚ) ^ 2 =
      (N : ℚ) * ((N : ℚ) - 1) * (2 * (N : ℚ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact closed-form cubic expression for `primalPhi k` for all $k \ge 1$. -/
theorem primalPhi_closed_form (k : ℕ) (hk : 1 ≤ k) :
    primalPhi k =
      ((125 * (k : ℚ)) * (125 * (k : ℚ) - 1) * (250 * (k : ℚ) - 1) -
        (50 * (k : ℚ)) * (50 * (k : ℚ) - 1) * (100 * (k : ℚ) - 1)) / 24 +
      (4 * (k : ℚ) + 1) * ((125 * (k : ℚ) - 1) ^ 2 + 50 * (k : ℚ)) / 4 := by
  unfold primalPhi
  have hpart : Finset.Icc (50 * k) (129 * k) =
      Finset.Ico (50 * k) (125 * k) ∪ Finset.Icc (125 * k) (129 * k) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.Ico (50 * k) (125 * k)) (Finset.Icc (125 * k) (129 * k)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    rw [Finset.mem_Ico] at h1
    rw [Finset.mem_Icc] at h2
    omega
  rw [hpart, Finset.sum_union hdisj]
  -- First sum: `r ∈ [50k, 125k)`, where `min (r^2 / 4) (r^2 / 4 + 50k / 4) = r^2 / 4`
  have hsum1 : ∑ r ∈ Finset.Ico (50 * k) (125 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r) =
      ((125 * (k : ℚ)) * (125 * (k : ℚ) - 1) * (250 * (k : ℚ) - 1) -
        (50 * (k : ℚ)) * (50 * (k : ℚ) - 1) * (100 * (k : ℚ) - 1)) / 24 := by
    have hcongr : ∑ r ∈ Finset.Ico (50 * k) (125 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r) =
        ∑ r ∈ Finset.Ico (50 * k) (125 * k), (r : ℚ) ^ 2 / 4 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [primalPrefixTS_lt_gamma k hk r hr.1 hr.2]
      exact min_eq_left (by linarith [show (0 : ℚ) ≤ (50 * (k : ℚ)) / 4 by positivity])
    rw [hcongr, ← Finset.sum_div]
    have hrange : ∑ r ∈ Finset.Ico (50 * k) (125 * k), (r : ℚ) ^ 2 =
        (∑ r ∈ Finset.range (125 * k), (r : ℚ) ^ 2) -
        (∑ r ∈ Finset.range (50 * k), (r : ℚ) ^ 2) := by
      have hu : Finset.range (125 * k) = Finset.range (50 * k) ∪ Finset.Ico (50 * k) (125 * k) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range (50 * k)) (Finset.Ico (50 * k) (125 * k)) := by
        rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; omega
      rw [hu, Finset.sum_union hd]
      ring
    rw [hrange, sum_range_sq_rat, sum_range_sq_rat]
    push_cast
    ring
  -- Second sum: `r ∈ [125k, 129k]`, where `min (r^2 / 4) (plateau) = plateau`
  have hsum2 : ∑ r ∈ Finset.Icc (125 * k) (129 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r) =
      (4 * (k : ℚ) + 1) * ((125 * (k : ℚ) - 1) ^ 2 + 50 * (k : ℚ)) / 4 := by
    have hcongr : ∑ r ∈ Finset.Icc (125 * k) (129 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r) =
        ∑ _r ∈ Finset.Icc (125 * k) (129 * k),
          ((125 * (k : ℚ) - 1) ^ 2 + 50 * (k : ℚ)) / 4 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Icc] at hr
      rw [primalPrefixTS_ge_gamma k hk r hr.1]
      have hle : (125 * (k : ℚ) - 1) ^ 2 / 4 + (50 * (k : ℚ)) / 4 ≤ (r : ℚ) ^ 2 / 4 := by
        have hrq : 125 * (k : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr.1
        have hkq : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
        nlinarith
      rw [min_eq_right hle]
      ring
    rw [hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((129 * k + 1 - 125 * k : ℕ) : ℚ) = 4 * (k : ℚ) + 1 := by
      have : 125 * k ≤ 129 * k + 1 := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcard]
    ring
  rw [hsum1, hsum2]

/-- Exact rational identity for the primal cubic ratio at scale $k \ge 1$. -/
theorem primalCubicRatio_closed_form (k : ℕ) (hk : 1 ≤ k) :
    primalCubicRatio k =
      shitovConst + (49575 * (k : ℚ) ^ 2 - 1101 * (k : ℚ) + 6) /
        (12 * (258 * (k : ℚ)) ^ 3) := by
  unfold primalCubicRatio shitovConst
  rw [primalPhi_closed_form k hk]
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk
  field_simp [hk0]
  ring

/-- Explicit certification at $n = 5160 = 258 \times 20$:
    achieves $\frac{45449829331}{274776192000} > \frac{8257}{49923} > \frac{8256}{49923}$. -/
theorem primalCubicRatio_k20 :
    primalCubicRatio 20 = 45449829331 / 274776192000 ∧
      (8256 : ℚ) / 49923 < primalCubicRatio 20 ∧
      shitovConst < primalCubicRatio 20 := by
  rw [primalCubicRatio_closed_form 20 (by omega)]
  unfold shitovConst
  norm_num

/-- Primal approximation property: `primalCubicRatio k` strictly exceeds $\frac{8257}{49923}$
    for every $k \ge 1$ and comes within every rational $\varepsilon > 0$ for some $k \ge 1$
    (tail convergence follows via `primalCubicRatio_closed_form`). -/
theorem primalCubicRatio_approaches_shitovConst :
    (∀ k : ℕ, 1 ≤ k → shitovConst < primalCubicRatio k) ∧
    (∀ ε : ℚ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ primalCubicRatio k < shitovConst + ε) := by
  constructor
  · intro k hk
    rw [primalCubicRatio_closed_form k hk]
    have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
    have hnum : 0 < 49575 * (k : ℚ) ^ 2 - 1101 * (k : ℚ) + 6 := by nlinarith
    have hden : 0 < 12 * (258 * (k : ℚ)) ^ 3 := by positivity
    linarith [div_pos hnum hden]
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    refine ⟨k + 1, by omega, ?_⟩
    rw [primalCubicRatio_closed_form (k + 1) (by omega)]
    have hk1 : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
    have hgt : 1 / ε < ((k + 1 : ℕ) : ℚ) := by
      have : (k : ℚ) < ((k + 1 : ℕ) : ℚ) := by push_cast; linarith
      linarith
    have hinv : 1 / ((k + 1 : ℕ) : ℚ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      rw [div_lt_iff₀ hε] at hgt
      linarith
    have hgap : (49575 * ((k + 1 : ℕ) : ℚ) ^ 2 - 1101 * ((k + 1 : ℕ) : ℚ) + 6) /
        (12 * (258 * ((k + 1 : ℕ) : ℚ)) ^ 3) ≤ 1 / ((k + 1 : ℕ) : ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    linarith

end CernyAutomata
