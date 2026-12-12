/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.PrimalDualBarrier
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Tactic

/-!
# Complete 3-Regime Exact Rational Proof of $\lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$,
Pin–Frankl Crossover $n = 159$, and Refutation of $+\frac{1}{6} n^2$ at $n = 1000$

Unconditionally proves over `ℚ` / `ℤ` / `ℕ` (zero real analysis, zero logarithms, zero `native_decide`):

1. **Closed-form polynomials & exact Pin–Frankl crossovers:**
   - `as24_small_ge_pinFrankl`: $\mathrm{PF}(n) \le \lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$
     for all $1 \le n \le 158$ (with `657,361 > 657,358` at $n = 158$).
   - `as24_lt_pinFrankl_ge_159`: $\lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor < \mathrm{PF}(n)$
     for **all $n \ge 159$** (`669,889 < 669,919` at $n = 159$).
   - `three_regime_crossover_1101` (the baseline $+\frac{7}{5} n^2$ polynomial crosses at $n = 1101$) and
     `szykula_crossover_724` (Szykuła Theorem 11 crosses at $n = 724$).
2. **Coupled telescoping dual derived from corank-gap inequalities (`SinkFreeCorankProfile`):**
   - Proves dual feasibility $0 \le \mu_r \le 1$, exact suffix telescoping $M_t$, and the global
     weight bound $2 t (1 + M_t) \le 2 K + 2 \gamma$ (`two_t_one_add_M_le`), deriving both
     `corankProfile_le_dualUpperBound` and the `k_early = 4` Frankl refinement
     `corankProfile_le_dualUpperBound_early4`.
3. **Exact 13-block geometric harmonic bound (`harmonicSum_13block_bound`, `harmonicSum_le_323_184`):**
   For $\gamma = \lfloor \frac{125 n}{258} \rfloor$ and $\lceil \frac{n}{9} \rceil + 1 \le \beta \le \gamma$,
   proves $(\frac{9}{8})^{13} > \frac{375}{86}$, $\sum_{u = \beta + 1}^\gamma \frac{1}{u} \le \frac{13}{8} + \frac{9}{\beta + 1}$ ($n \ge 159$), and $\le \frac{323}{184}$ ($n \ge 601$).
4. **Three analytic regimes ($n \ge 159 / 601 / 843$), finite bridge ($159 \le n \le 842$), and combined summary:**
   - **No-large-gap & Regime A ($\gamma < \rho \le m$, $n \ge 159$):**
     $\frac{15220387}{103041072} n^3 + \frac{1}{2} n^2 < \frac{8257}{49923} n^3$ (`regimeA_bound`).
   - **Regime B ($1 \le \rho < \beta_0$, $n \ge 601$):**
     Exact cubic envelope $\frac{2125931}{12880134} n^3 + \frac{9072139}{55114992} n^2 + \frac{1797901}{854496} n + \frac{1}{6} < \frac{8257}{49923} n^3 + \frac{1}{5} n^2$
     with cubic slack $\frac{4375}{12880134} > \frac{1}{3000}$ (`regimeB_analytic_bound`).
   - **Regime C ($\beta_0 \le \rho \le \gamma$, $n \ge 843$):**
     Exact cancellation $\partial_\alpha C_2(x_0) = 0$, $C_2(x_0) \le \frac{535243}{3061944} < \frac{1}{5}$,
     and exact SOS remainder $\frac{8257}{49923} n^3 + \frac{535243}{3061944} n^2 + \frac{14004274475}{659670912} n + 6 < \frac{8257}{49923} n^3 + \frac{1}{5} n^2$
     (`regimeC_analytic_bound`).
   - **Finite bridge ($159 \le n \le 842$):** exact unimodality (`ρ = b0 - 1` for B, `ρ = ρ*(n)` for C)
     plus pure-kernel integer cross-multiplication (`finite_bridge_159_to_842`).
   - **Master theorem (`as24_theorem_1_2_all_n`)**: combines small-$n$ Pin–Frankl dominance ($1 \le n \le 158$),
     triangular Rystsov bound ($n \ge 2$), `SinkFreeCorankProfile` bound ($n \ge 159$), and strict crossover ($n \ge 159$).
5. **Explicit refutation of $+\frac{1}{6} n^2$ at $n = 1000$ (`as24_refute_one_sixth_at_1000`):**
   Certifies `⌊dualUpperBound 1000 200 200 484⌋ = 165,566,213 > 165,561,374 = oneSixthPoly 1000`
   via exact outward integer rounding at scale $10^9$.
-/

@[expose] public section

namespace CernyAutomata

/-! ### Closed-Form Polynomial Bounds & Pin–Frankl Crossovers -/

lemma as24ClosedRat_eq_div (n : ℕ) :
    as24ClosedRat n = ((41285 * n ^ 3 + 49923 * n ^ 2 : ℕ) : ℚ) / 249615 := by
  unfold as24ClosedRat shitovConst
  push_cast
  ring

/-- Links rational floor `⌊as24ClosedRat n⌋` to natural-number Euclidean division `as24ClosedPoly n`. -/
theorem floor_as24ClosedRat (n : ℕ) :
    ⌊as24ClosedRat n⌋ = (as24ClosedPoly n : ℤ) := by
  rw [as24ClosedRat_eq_div]
  unfold as24ClosedPoly
  rw [Int.floor_eq_iff]
  set A : ℕ := 41285 * n ^ 3 + 49923 * n ^ 2
  have hdiv : 249615 * (A / 249615) + A % 249615 = A := Nat.div_add_mod A 249615
  have hmod : A % 249615 < 249615 := Nat.mod_lt A (by omega)
  have hlo : ((A / 249615 : ℕ) : ℚ) * 249615 ≤ (A : ℚ) := by
    exact_mod_cast (show (A / 249615) * 249615 ≤ A by omega)
  have hhi : (A : ℚ) < ((A / 249615 : ℕ) + 1 : ℚ) * 249615 := by
    exact_mod_cast (show A < (A / 249615 + 1) * 249615 by omega)
  constructor
  · rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 249615)]
    exact hlo
  · rw [div_lt_iff₀ (by norm_num : (0 : ℚ) < 249615)]
    push_cast
    exact hhi

lemma nat_le_as24ClosedPoly_of_rat_le {n k : ℕ} (h : (k : ℚ) ≤ as24ClosedRat n) :
    k ≤ as24ClosedPoly n := by
  have hfl : (k : ℤ) ≤ ⌊as24ClosedRat n⌋ := Int.le_floor.mpr (by exact_mod_cast h)
  rw [floor_as24ClosedRat] at hfl
  exact_mod_cast hfl

private lemma six_dvd_tri_triple (a : ℕ) : 6 ∣ a * (a + 1) * (a + 2) := by
  have hdiv : a = 6 * (a / 6) + a % 6 := (Nat.div_add_mod a 6).symm
  set q := a / 6
  have hmod : a % 6 = 0 ∨ a % 6 = 1 ∨ a % 6 = 2 ∨ a % 6 = 3 ∨ a % 6 = 4 ∨ a % 6 = 5 := by omega
  rcases hmod with h | h | h | h | h | h <;> rw [hdiv, h]
  · refine ⟨q * (6 * q + 1) * (6 * q + 2), ?_⟩; ring
  · refine ⟨(6 * q + 1) * (3 * q + 1) * (2 * q + 1), ?_⟩; ring
  · refine ⟨(3 * q + 1) * (2 * q + 1) * (6 * q + 4), ?_⟩; ring
  · refine ⟨(2 * q + 1) * (3 * q + 2) * (6 * q + 5), ?_⟩; ring
  · refine ⟨(6 * q + 4) * (6 * q + 5) * (q + 1), ?_⟩; ring
  · refine ⟨(6 * q + 5) * (q + 1) * (6 * q + 7), ?_⟩; ring

lemma six_dvd_cube_sub (n : ℕ) : 6 ∣ (n ^ 3 - n) := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : (m + 1) ^ 3 - (m + 1) = m * (m + 1) * (m + 2) := by
      have hle : m + 1 ≤ (m + 1) ^ 3 := by
        have : (m + 1) ^ 3 = (m + 1) * (m + 1) * (m + 1) := by ring
        nlinarith
      zify [hle]
      ring
    rw [h1]
    exact six_dvd_tri_triple m

/-- Exact crossover values at $n = 158$ and $n = 159$. -/
theorem as24_crossover_158_159 :
    as24ClosedPoly 158 = 657361 ∧ pinFrankl 158 = 657358 ∧
    as24ClosedPoly 159 = 669889 ∧ pinFrankl 159 = 669919 := by
  decide

/-- Small-$n$ regime ($1 \le n \le 158$): Pin–Frankl is $\le \lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$. -/
theorem as24_small_ge_pinFrankl (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 158) :
    pinFrankl n ≤ as24ClosedPoly n := by
  by_cases h3 : n ≤ 3
  · interval_cases n <;> decide
  · by_cases h158 : n = 158
    · subst h158; decide
    · unfold pinFrankl as24ClosedPoly
      simp only [h3, ↓reduceIte]
      have hle : ((n ^ 3 - n) / 6 - 1) * 249615 ≤ 41285 * n ^ 3 + 49923 * n ^ 2 := by
        have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
        have hn3_ge : n + 6 ≤ n ^ 3 := by
          have : n ^ 3 = n * n * n := by ring
          nlinarith
        have hpos : 1 ≤ (n ^ 3 - n) / 6 := by omega
        zify [show n ≤ n ^ 3 by omega, hpos] at h6 ⊢
        have hn_lo : (4 : ℤ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
        have hn_hi : (n : ℤ) ≤ 157 := by exact_mod_cast (show n ≤ 157 by omega)
        have h99 : (0 : ℤ) ≤ (99846 - 635 * (n : ℤ)) * (n : ℤ) ^ 2 + 83205 * (n : ℤ) + 499230 := by
          nlinarith [sq_nonneg (n : ℤ)]
        linarith
      exact (Nat.le_div_iff_mul_le (by omega)).mpr hle

/-- Permanent crossover: `as24ClosedPoly n < pinFrankl n` for ALL $n \ge 159$. -/
theorem as24_lt_pinFrankl_ge_159 (n : ℕ) (hn : 159 ≤ n) :
    as24ClosedPoly n < pinFrankl n := by
  unfold as24ClosedPoly pinFrankl
  simp only [show ¬ n ≤ 3 by omega, ↓reduceIte]
  have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
  have hn3_ge : n + 6 ≤ n ^ 3 := by
    have : n ^ 3 = n * n * n := by ring
    nlinarith
  have hpos : 1 ≤ (n ^ 3 - n) / 6 := by omega
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  zify [show n ≤ n ^ 3 by omega, hpos] at h6 ⊢
  have hn_z : (159 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hdiff : (0 : ℤ) < 635 * (n : ℤ) ^ 3 - 99846 * (n : ℤ) ^ 2 - 83205 * (n : ℤ) - 499230 := by
    have : 635 * (n : ℤ) ^ 3 - 99846 * (n : ℤ) ^ 2 - 83205 * (n : ℤ) - 499230 =
        635 * ((n : ℤ) - 159) ^ 3 + 203049 * ((n : ℤ) - 159) ^ 2 +
        16326072 * ((n : ℤ) - 159) + 14560614 := by ring
    rw [this]
    have hk : (0 : ℤ) ≤ (n : ℤ) - 159 := by linarith
    positivity
  linarith

/-- The baseline $+\frac{7}{5} n^2$ polynomial crosses Pin–Frankl at $n = 1101$. -/
theorem three_regime_crossover_1101 :
    pinFrankl 1100 ≤ threeRegimeClosedPoly 1100 ∧
    ∀ n : ℕ, 1101 ≤ n → threeRegimeClosedPoly n < pinFrankl n := by
  constructor
  · decide
  · intro n hn
    unfold threeRegimeClosedPoly pinFrankl
    simp only [show ¬ n ≤ 3 by omega, ↓reduceIte]
    have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
    have hn3_ge : n + 6 ≤ n ^ 3 := by
      have : n ^ 3 = n * n * n := by ring
      nlinarith
    have hpos : 1 ≤ (n ^ 3 - n) / 6 := by omega
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    zify [show n ≤ n ^ 3 by omega, hpos] at h6 ⊢
    have hn_z : (1101 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hdiff : (0 : ℤ) < 635 * (n : ℤ) ^ 3 - 698922 * (n : ℤ) ^ 2 - 83205 * (n : ℤ) - 499230 := by
      have : 635 * (n : ℤ) ^ 3 - 698922 * (n : ℤ) ^ 2 - 83205 * (n : ℤ) - 499230 =
          635 * ((n : ℤ) - 1101) ^ 3 + 1398483 * ((n : ℤ) - 1101) ^ 2 +
          770133456 * ((n : ℤ) - 1101) + 166090878 := by ring
      rw [this]
      have hk : (0 : ℤ) ≤ (n : ℤ) - 1101 := by linarith
      positivity
    linarith

/-- Szykuła (2018) Theorem 11 closed-form crossover at $n = 724$. -/
theorem szykula_crossover_724 :
    pinFrankl 723 ≤ szykulaPoly 723 ∧
    ∀ n : ℕ, 724 ≤ n → szykulaPoly n < pinFrankl n := by
  constructor
  · decide
  · intro n hn
    unfold szykulaPoly pinFrankl
    simp only [show ¬ n ≤ 3 by omega, ↓reduceIte]
    have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
    have hn3_ge : n + 6 ≤ n ^ 3 := by
      have : n ^ 3 = n * n * n := by ring
      nlinarith
    have hpos : 1 ≤ (n ^ 3 - n) / 6 := by omega
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hbig : 10648 ≤ 85059 * n ^ 3 + 90024 * n ^ 2 + 196504 * n := by nlinarith
    zify [show n ≤ n ^ 3 by omega, hpos, hbig] at h6 ⊢
    have hn_z : (724 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hdiff : (0 : ℤ) <
        125 * (n : ℤ) ^ 3 - 90024 * (n : ℤ) ^ 2 - 281688 * (n : ℤ) - 500456 := by
      have : 125 * (n : ℤ) ^ 3 - 90024 * (n : ℤ) ^ 2 - 281688 * (n : ℤ) - 500456 =
          125 * ((n : ℤ) - 724) ^ 3 + 181476 * ((n : ℤ) - 724) ^ 2 +
          65929560 * ((n : ℤ) - 724) + 45065208 := by ring
      rw [this]
      have hk : (0 : ℤ) ≤ (n : ℤ) - 724 := by linarith
      positivity
    linarith

/-! ### Coupled Telescoping Dual & Harmonic Sums -/

/-- Explicit telescoping dual weights $\mu_r \in [0, 1]$ for `r ∈ [ρ, m]`. -/
def telWeight (n β γ r : ℕ) : ℚ :=
  let m := (n - 1) / 2
  let K := γ * (m - γ + 1)
  if r < β then 0
  else if r < γ then (K : ℚ) / ((r : ℚ) * ((r : ℚ) + 1))
  else 1

/-- Suffix sum $M_t = \sum_{r = \max(\rho, t)}^m \mu_r$. -/
def telSuffixSum (n ρ β γ t : ℕ) : ℚ :=
  let m := (n - 1) / 2
  ∑ r ∈ Finset.Ico (max ρ t) (m + 1), telWeight n β γ r

/-- Exact telescoping identity $\sum_{r = a}^{b - 1} \frac{1}{r(r + 1)} = \frac{1}{a} - \frac{1}{b}$ for $1 \le a \le b$. -/
lemma sum_Ico_inv_mul_succ (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (1 : ℚ) / ((r : ℚ) * ((r : ℚ) + 1)) =
      (1 : ℚ) / (a : ℚ) - (1 : ℚ) / (b : ℚ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : a + d ∉ Finset.Ico a (a + d) := by simp
    rw [hstep, Finset.sum_insert hnot, ih (by omega)]
    have h1 : ((a + d : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show a + d ≠ 0 by omega)
    have h2 : ((a + (d + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show a + (d + 1) ≠ 0 by omega)
    push_cast at h1 h2 ⊢
    field_simp [h1, h2]
    ring

/-- Dual feasibility $0 \le \mu_r \le 1$ whenever $K \le \beta(\beta + 1)$ and $1 \le \beta$. -/
lemma telWeight_mem_Icc (n β γ r : ℕ) (hβ1 : 1 ≤ β)
    (hK : γ * ((n - 1) / 2 - γ + 1) ≤ β * (β + 1)) :
    0 ≤ telWeight n β γ r ∧ telWeight n β γ r ≤ 1 := by
  unfold telWeight
  dsimp only
  split_ifs with h1 h2
  · exact ⟨le_rfl, by norm_num⟩
  · constructor
    · positivity
    · have hrβ : β ≤ r := by omega
      have hden_pos : (0 : ℚ) < (r : ℚ) * ((r : ℚ) + 1) := by
        have : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast (show 1 ≤ r by omega)
        positivity
      rw [div_le_one hden_pos]
      have hle_nat : γ * ((n - 1) / 2 - γ + 1) ≤ r * (r + 1) :=
        le_trans hK (Nat.mul_le_mul hrβ (by omega))
      exact_mod_cast hle_nat
  · exact ⟨by norm_num, le_rfl⟩

/-- Exact evaluation of the telescoping suffix sum $M_t$ on all three ranges. -/
lemma telSuffixSum_exact (n ρ β γ t : ℕ) (hρβ : ρ ≤ β) (hβ1 : 1 ≤ β)
    (hβγ : β ≤ γ) (hγm : γ ≤ (n - 1) / 2) (_ht1 : 1 ≤ t) (htm : t ≤ (n - 1) / 2) :
    let m := (n - 1) / 2
    let K : ℚ := (γ * (m - γ + 1) : ℕ)
    (γ ≤ t → telSuffixSum n ρ β γ t = ((m - t + 1 : ℕ) : ℚ)) ∧
    (β ≤ t → t ≤ γ → telSuffixSum n ρ β γ t = K / (t : ℚ)) ∧
    (t < β → telSuffixSum n ρ β γ t = K / (β : ℚ)) := by
  dsimp only
  set m := (n - 1) / 2
  set K_nat := γ * (m - γ + 1)
  have hγpos : (γ : ℚ) ≠ 0 := by exact_mod_cast (show γ ≠ 0 by omega)
  have htop_sum : ∀ a : ℕ, γ ≤ a → a ≤ m + 1 →
      ∑ r ∈ Finset.Ico a (m + 1), telWeight n β γ r = ((m + 1 - a : ℕ) : ℚ) := by
    intro a ha ham
    have hcongr : ∀ r ∈ Finset.Ico a (m + 1), telWeight n β γ r = 1 := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      unfold telWeight
      have h1 : ¬ r < β := by omega
      have h2 : ¬ r < γ := by omega
      simp [h1, h2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hmid_sum : ∀ a : ℕ, β ≤ a → a ≤ γ →
      ∑ r ∈ Finset.Ico a (m + 1), telWeight n β γ r = (K_nat : ℚ) / (a : ℚ) := by
    intro a ha hag
    have hpart : Finset.Ico a (m + 1) = Finset.Ico a γ ∪ Finset.Ico γ (m + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico a γ) (Finset.Ico γ (m + 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj, htop_sum γ le_rfl (by omega)]
    have hcongr : ∀ r ∈ Finset.Ico a γ,
        telWeight n β γ r = (K_nat : ℚ) * ((1 : ℚ) / ((r : ℚ) * ((r : ℚ) + 1))) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      unfold telWeight
      have h1 : ¬ r < β := by omega
      have h2 : r < γ := hr.2
      simp only [h1, ↓reduceIte, h2, m, K_nat]
      ring
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
      sum_Ico_inv_mul_succ a γ (by omega) hag]
    have ha0 : (a : ℚ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
    have hK_eq : (K_nat : ℚ) = (γ : ℚ) * ((m + 1 - γ : ℕ) : ℚ) := by
      have : m - γ + 1 = m + 1 - γ := by omega
      simp only [K_nat, this, Nat.cast_mul]
    rw [hK_eq]
    field_simp [ha0, hγpos]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hγt
    unfold telSuffixSum
    have hmax : max ρ t = t := max_eq_right (by omega)
    rw [hmax, htop_sum t hγt (by omega)]
    have : m + 1 - t = m - t + 1 := by omega
    rw [this]
  · intro hβt htγ
    unfold telSuffixSum
    have hmax : max ρ t = t := max_eq_right (by omega)
    rw [hmax]
    exact hmid_sum t hβt htγ
  · intro htβ
    unfold telSuffixSum
    dsimp only
    have hmax_le : max ρ t ≤ β := by omega
    have hpart : Finset.Ico (max ρ t) (m + 1) = Finset.Ico (max ρ t) β ∪ Finset.Ico β (m + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Ico (max ρ t) β) (Finset.Ico β (m + 1)) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hzero : ∑ r ∈ Finset.Ico (max ρ t) β, telWeight n β γ r = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      unfold telWeight
      simp [hr.2]
    rw [hzero, zero_add]
    exact hmid_sum β le_rfl hβγ

/-- Global coupled dual weight bound: $2 t (1 + M_t) \le 2 K + 2 \gamma$ across ALL $1 \le t \le m$
    whenever $\rho \le \beta \le \gamma \le m$ and $m + 2 \le 2 \gamma$. -/
theorem two_t_one_add_M_le (n ρ β γ t : ℕ) (hρβ : ρ ≤ β) (hβ1 : 1 ≤ β)
    (hβγ : β ≤ γ) (hγm : γ ≤ (n - 1) / 2) (h2γ : (n - 1) / 2 + 2 ≤ 2 * γ)
    (ht1 : 1 ≤ t) (htm : t ≤ (n - 1) / 2) :
    let m := (n - 1) / 2
    let K : ℚ := (γ * (m - γ + 1) : ℕ)
    2 * (t : ℚ) * (1 + telSuffixSum n ρ β γ t) ≤ 2 * K + 2 * (γ : ℚ) := by
  dsimp only
  set m := (n - 1) / 2
  set K_nat := γ * (m - γ + 1)
  obtain ⟨hhi, hmid, hlo⟩ := telSuffixSum_exact n ρ β γ t hρβ hβ1 hβγ hγm ht1 htm
  by_cases htγ : γ ≤ t
  · rw [hhi htγ]
    have h1 : t * (m - t + 2) ≤ γ * (m - γ + 2) := by
      zify [show t ≤ m by omega, show γ ≤ m by omega]
      have hdiff : (γ : ℤ) * (m - γ + 2) - t * (m - t + 2) =
          ((t : ℤ) - γ) * ((t : ℤ) + γ - m - 2) := by ring
      have hnn : 0 ≤ ((t : ℤ) - γ) * ((t : ℤ) + γ - m - 2) := by
        have ha : (0 : ℤ) ≤ (t : ℤ) - γ := by omega
        have hb : (0 : ℤ) ≤ (t : ℤ) + γ - m - 2 := by omega
        exact mul_nonneg ha hb
      linarith
    have h2 : (K_nat : ℚ) + (γ : ℚ) = ((γ * (m - γ + 2) : ℕ) : ℚ) := by
      have : γ * (m - γ + 1) + γ = γ * (m - γ + 2) := by ring
      exact_mod_cast this
    have h3 : (t : ℚ) * (1 + ((m - t + 1 : ℕ) : ℚ)) = ((t * (m - t + 2) : ℕ) : ℚ) := by
      push_cast; ring
    have h1q : ((t * (m - t + 2) : ℕ) : ℚ) ≤ ((γ * (m - γ + 2) : ℕ) : ℚ) := by exact_mod_cast h1
    linarith
  · by_cases hβt : β ≤ t
    · rw [hmid hβt (by omega)]
      have ht0 : (t : ℚ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      have hmul : 2 * (t : ℚ) * (1 + (K_nat : ℚ) / (t : ℚ)) = 2 * (t : ℚ) + 2 * (K_nat : ℚ) := by
        field_simp [ht0]
      rw [hmul]
      have : (t : ℚ) ≤ (γ : ℚ) := by exact_mod_cast (show t ≤ γ by omega)
      linarith
    · rw [hlo (by omega)]
      have hβpos : (0 : ℚ) < (β : ℚ) := by exact_mod_cast (show 0 < β by omega)
      have htβ : (t : ℚ) ≤ (β : ℚ) := by exact_mod_cast (show t ≤ β by omega)
      have hβγq : (β : ℚ) ≤ (γ : ℚ) := by exact_mod_cast hβγ
      have hfrac : (t : ℚ) * ((K_nat : ℚ) / (β : ℚ)) ≤ (K_nat : ℚ) := by
        rw [mul_div_assoc', div_le_iff₀ hβpos]
        have hKnn : (0 : ℚ) ≤ (K_nat : ℚ) := by positivity
        nlinarith
      linarith

/-- Exact `k_early = 4` Frankl refinement of the telescoping dual upper bound (valid for `5 ≤ ρ ≤ γ`,
    `9 ≤ β ≤ γ`). -/
def dualUpperBoundEarly4 (n ρ β γ : ℕ) : ℚ :=
  let m := (n - 1) / 2
  let K : ℚ := (γ * (m - γ + 1) : ℕ)
  1 + (2 * K + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) + 34 + 36 * K / (β : ℚ)
    + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
    - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
    - (K / 2 * ((γ : ℚ) - (β : ℚ)) - K * harmonicSum β γ)
    - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6

/-- Exact hockey-stick sum $\sum_{j = 0}^{N - 1} \frac{(j + 1)(j + 2)}{2} = \frac{N(N + 1)(N + 2)}{6}$ in `ℚ`. -/
lemma sum_range_triangular_rat (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2 =
      (N : ℚ) * ((N : ℚ) + 1) * ((N : ℚ) + 2) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact falling-triangular sum $\sum_{r = a}^{b} \frac{r(r - 1)}{2} = \frac{b(b^2 - 1) - a(a - 1)(a - 2)}{6}$ in `ℚ`. -/
lemma sum_Icc_falling_tri_rat (a b : ℕ) (hab : a ≤ b + 1) :
    ∑ r ∈ Finset.Ico a (b + 1), (r : ℚ) * ((r : ℚ) - 1) / 2 =
      ((b : ℚ) * ((b : ℚ) ^ 2 - 1) - (a : ℚ) * ((a : ℚ) - 1) * ((a : ℚ) - 2)) / 6 := by
  induction b with
  | zero =>
    have ha : a = 0 ∨ a = 1 := by omega
    rcases ha with rfl | rfl <;> simp
  | succ b ih =>
    by_cases heq : a = b + 2
    · rw [heq, Finset.Ico_self, Finset.sum_empty]
      push_cast
      ring
    · have hstep : Finset.Ico a (b + 2) = insert (b + 1) (Finset.Ico a (b + 1)) := by
        ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : (b + 1) ∉ Finset.Ico a (b + 1) := by simp
      rw [hstep, Finset.sum_insert hnot, ih (by omega)]
      push_cast
      ring

/-- Exact sum of Frankl caps over `[ρ, n - 2]`. -/
lemma sum_Ico_frankl_tail (n ρ : ℕ) (hρ : ρ ≤ n - 1) (hn1 : 1 ≤ n) :
    ∑ j ∈ Finset.Ico ρ (n - 1), ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2 =
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 := by
  have hu : Finset.range (n - 1) = Finset.range ρ ∪ Finset.Ico ρ (n - 1) := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range ρ) (Finset.Ico ρ (n - 1)) := by
    rw [Finset.disjoint_left]; intro j h1 h2; simp at h1 h2; omega
  have htot := sum_range_triangular_rat (n - 1)
  have hpre := sum_range_triangular_rat ρ
  rw [hu, Finset.sum_union hd, hpre] at htot
  have hcast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn1]; simp
  rw [hcast] at htot
  linarith

/-- Master corank-gap convex-combination derivation: reduces `P.totalReset` to the telescoping dual
    expression (both generic and `k_early = 4` forms). -/
lemma corankProfile_telescoping_core {n : ℕ} (P : SinkFreeCorankProfile n)
    (hn : 4 ≤ n) (ρ β γ : ℕ)
    (hρ1 : 1 ≤ ρ) (hρβ : ρ ≤ β) (hβγ : β ≤ γ) (hγm : γ ≤ (n - 1) / 2)
    (hK : γ * ((n - 1) / 2 - γ + 1) ≤ β * (β + 1))
    (hδρ : 2 * ((n - 1) / 2) < P.δ ρ)
    (hδlt : ∀ j : ℕ, 1 ≤ j → j < ρ → P.δ j ≤ 2 * ((n - 1) / 2)) :
    let m := (n - 1) / 2
    let K : ℚ := (γ * (m - γ + 1) : ℕ)
    (P.totalReset : ℚ) ≤
      1 + (∑ j ∈ Finset.Ico 1 ρ,
            if P.δ j = 0 then (0 : ℚ)
            else (P.δ j : ℚ) +
              2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2))
        + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
        - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
        - (K / 2 * ((γ : ℚ) - (β : ℚ)) - K * harmonicSum β γ)
        - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 := by
  dsimp only
  set m := (n - 1) / 2
  set K_nat := γ * (m - γ + 1)
  let s : ℕ → ℕ := fun t => ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ P.δ j ∧ P.δ j ≤ 2 * t)).card
  -- Split `range (n - 1)` into `{0} ∪ Ico 1 ρ ∪ Ico ρ (m + 1) ∪ Ico (m + 1) (n - 1)`
  have hm_lt : m + 1 ≤ n - 1 := by omega
  have hrange_split : ∑ j ∈ Finset.range (n - 1), (P.δ j : ℚ) =
      1 + (∑ j ∈ Finset.Ico 1 ρ, (P.δ j : ℚ)) +
      (∑ r ∈ Finset.Ico ρ (m + 1), (P.δ r : ℚ)) +
      (∑ j ∈ Finset.Ico (m + 1) (n - 1), (P.δ j : ℚ)) := by
    have h0 : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h1 : Finset.Ico 1 (n - 1) = Finset.Ico 1 ρ ∪ Finset.Ico ρ (n - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have h2 : Finset.Ico ρ (n - 1) = Finset.Ico ρ (m + 1) ∪ Finset.Ico (m + 1) (n - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Ico 1 ρ) (Finset.Ico ρ (n - 1)) := by
      rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
    have hd2 : Disjoint (Finset.Ico ρ (m + 1)) (Finset.Ico (m + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
    rw [h0, Finset.sum_insert (by simp), P.δ_zero, Nat.cast_one,
      h1, Finset.sum_union hd1, h2, Finset.sum_union hd2]
    ring
  -- Bound each `δ j` for `j ∈ Ico (m + 1) (n - 1)` by Frankl's cap
  have htail_le : ∑ j ∈ Finset.Ico (m + 1) (n - 1), (P.δ j : ℚ) ≤
      ∑ j ∈ Finset.Ico (m + 1) (n - 1), ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2 := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hf := P.δ_frankl j hj.2
    have h2 : ((j + 1) * (j + 2) / 2 : ℕ) * 2 = (j + 1) * (j + 2) := by
      have hpar : (j + 1) * (j + 2) % 2 = 0 := by
        by_cases h : j % 2 = 0
        · have : (j + 2) % 2 = 0 := by omega
          rw [Nat.mul_mod, this]; simp
        · have : (j + 1) % 2 = 0 := by omega
          rw [Nat.mul_mod, this]; simp
      omega
    have hfq : (P.δ j : ℚ) * 2 ≤ ((j : ℚ) + 1) * ((j : ℚ) + 2) := by
      have : P.δ j * 2 ≤ (j + 1) * (j + 2) := by omega
      exact_mod_cast this
    linarith
  -- Convex combination on `r ∈ Ico ρ (m + 1)` with weight `μ r = telWeight n β γ r ∈ [0, 1]`
  have hmid_le : ∑ r ∈ Finset.Ico ρ (m + 1), (P.δ r : ℚ) ≤
      (∑ r ∈ Finset.Ico ρ (m + 1), ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2)
      - (∑ r ∈ Finset.Ico ρ (m + 1), telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2))
      + ∑ r ∈ Finset.Ico ρ (m + 1),
          2 * telWeight n β γ r * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ)) := by
    have hpt : ∀ r ∈ Finset.Ico ρ (m + 1),
        (P.δ r : ℚ) ≤ ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2
          - telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2)
          + 2 * telWeight n β γ r * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ)) := by
      intro r hr
      rw [Finset.mem_Ico] at hr
      obtain ⟨hμ0, hμ1⟩ := telWeight_mem_Icc n β γ r (by omega) hK
      have hf := P.δ_frankl r (by omega)
      have hfq : (P.δ r : ℚ) ≤ ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2 := by
        have hpar : (r + 1) * (r + 2) % 2 = 0 := by
          by_cases h : r % 2 = 0
          · have : (r + 2) % 2 = 0 := by omega
            rw [Nat.mul_mod, this]; simp
          · have : (r + 1) % 2 = 0 := by omega
            rw [Nat.mul_mod, this]; simp
        have : P.δ r * 2 ≤ (r + 1) * (r + 2) := by omega
        have h2 : (P.δ r : ℚ) * 2 ≤ ((r : ℚ) + 1) * ((r : ℚ) + 2) := by exact_mod_cast this
        linarith
      have haoc := P.avoid_or_compress ρ hρ1 (by omega) hδρ hδlt r hr.1 (by omega)
      have haocq : (P.δ r : ℚ) ≤ 1 + 2 * (r : ℚ) + 2 * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ)) := by
        exact_mod_cast haoc
      have hcomb : (P.δ r : ℚ) = (1 - telWeight n β γ r) * (P.δ r : ℚ) + telWeight n β γ r * (P.δ r : ℚ) := by ring
      have h1 : (1 - telWeight n β γ r) * (P.δ r : ℚ) ≤
          (1 - telWeight n β γ r) * (((r : ℚ) + 1) * ((r : ℚ) + 2) / 2) :=
        mul_le_mul_of_nonneg_left hfq (by linarith)
      have h2 : telWeight n β γ r * (P.δ r : ℚ) ≤
          telWeight n β γ r * (1 + 2 * (r : ℚ) + 2 * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ))) :=
        mul_le_mul_of_nonneg_left haocq hμ0
      linarith [hcomb, h1, h2]
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    exact hsum
  -- Combine Frankl sums on `Ico ρ (m + 1)` and `Ico (m + 1) (n - 1)` into `Ico ρ (n - 1)`
  have hfrankl_comb :
      (∑ r ∈ Finset.Ico ρ (m + 1), ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2) +
      (∑ j ∈ Finset.Ico (m + 1) (n - 1), ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2) =
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 := by
    have h2 : Finset.Ico ρ (n - 1) = Finset.Ico ρ (m + 1) ∪ Finset.Ico (m + 1) (n - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd2 : Disjoint (Finset.Ico ρ (m + 1)) (Finset.Ico (m + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
    rw [← Finset.sum_union hd2, ← h2]
    exact sum_Ico_frankl_tail n ρ (by omega) (by omega)
  -- Evaluate the savings sum `∑_{r = ρ}^m μ_r r(r - 1)/2`
  have hsavings : ∑ r ∈ Finset.Ico ρ (m + 1), telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) =
      ((K_nat : ℚ) / 2 * ((γ : ℚ) - (β : ℚ)) - (K_nat : ℚ) * harmonicSum β γ) +
      ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 := by
    have hp1 : Finset.Ico ρ (m + 1) = Finset.Ico ρ β ∪ Finset.Ico β (m + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hp2 : Finset.Ico β (m + 1) = Finset.Ico β γ ∪ Finset.Ico γ (m + 1) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd1 : Disjoint (Finset.Ico ρ β) (Finset.Ico β (m + 1)) := by
      rw [Finset.disjoint_left]; intro r a b; simp at a b; omega
    have hd2 : Disjoint (Finset.Ico β γ) (Finset.Ico γ (m + 1)) := by
      rw [Finset.disjoint_left]; intro r a b; simp at a b; omega
    rw [hp1, Finset.sum_union hd1, hp2, Finset.sum_union hd2]
    have h0 : ∑ r ∈ Finset.Ico ρ β, telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [Finset.mem_Ico] at hr; unfold telWeight; simp [hr.2]
    have hmid_sav : ∑ r ∈ Finset.Ico β γ, telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) =
        (K_nat : ℚ) / 2 * ((γ : ℚ) - (β : ℚ)) - (K_nat : ℚ) * harmonicSum β γ := by
      have hcongr : ∀ r ∈ Finset.Ico β γ,
          telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) =
          (K_nat : ℚ) / 2 - (K_nat : ℚ) * ((1 : ℚ) / ((r : ℚ) + 1)) := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        unfold telWeight
        have h1 : ¬ r < β := by omega
        have h2 : r < γ := hr.2
        simp only [h1, ↓reduceIte, h2, m, K_nat]
        have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
        have hr1 : (r : ℚ) + 1 ≠ 0 := by positivity
        field_simp [hr0, hr1]
        ring
      rw [Finset.sum_congr rfl hcongr, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, ← Finset.mul_sum]
      unfold harmonicSum
      have hsub : ((γ - β : ℕ) : ℚ) = (γ : ℚ) - (β : ℚ) := by rw [Nat.cast_sub hβγ]
      rw [hsub]
      ring
    have htop_sav : ∑ r ∈ Finset.Ico γ (m + 1), telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) =
        ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 := by
      have hcongr : ∀ r ∈ Finset.Ico γ (m + 1),
          telWeight n β γ r * ((r : ℚ) * ((r : ℚ) - 1) / 2) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
        intro r hr
        rw [Finset.mem_Ico] at hr
        unfold telWeight
        have h1 : ¬ r < β := by omega
        have h2 : ¬ r < γ := by omega
        simp [h1, h2]
      rw [Finset.sum_congr rfl hcongr]
      exact sum_Icc_falling_tri_rat γ m (by omega)
    rw [h0, zero_add, hmid_sav, htop_sav]
  -- Swap the double sum `∑_{r = ρ}^m 2 μ_r ∑_{t = 1}^r t s_t = ∑_{t = 1}^m 2 t M_t s_t`
  have hswap : ∑ r ∈ Finset.Ico ρ (m + 1),
        2 * telWeight n β γ r * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ)) =
      ∑ t ∈ Finset.Icc 1 m, 2 * (t : ℚ) * telSuffixSum n ρ β γ t * (s t : ℚ) := by
    have hlhs : ∑ r ∈ Finset.Ico ρ (m + 1),
        2 * telWeight n β γ r * (∑ t ∈ Finset.Icc 1 r, (t : ℚ) * (s t : ℚ)) =
        ∑ r ∈ Finset.Ico ρ (m + 1), ∑ t ∈ Finset.Icc 1 m,
          if t ≤ r then 2 * telWeight n β γ r * ((t : ℚ) * (s t : ℚ)) else 0 := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_Ico] at hr
      rw [Finset.mul_sum, ← Finset.sum_filter]
      congr 1
      ext t
      simp only [Finset.mem_Icc, Finset.mem_filter]
      omega
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Ico ρ (m + 1)).filter (fun r => t ≤ r) = Finset.Ico (max ρ t) (m + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt]
    unfold telSuffixSum
    dsimp only
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Re-index `∑_{t = 1}^m 2 t M_t s_t` back over `j ∈ Ico 1 ρ`
  have hreindex : ∑ t ∈ Finset.Icc 1 m, 2 * (t : ℚ) * telSuffixSum n ρ β γ t * (s t : ℚ) =
      ∑ j ∈ Finset.Ico 1 ρ,
        if P.δ j = 0 then (0 : ℚ)
        else 2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2) := by
    have hs_eq : ∀ t ∈ Finset.Icc 1 m,
        2 * (t : ℚ) * telSuffixSum n ρ β γ t * (s t : ℚ) =
        ∑ j ∈ (Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ P.δ j ∧ P.δ j ≤ 2 * t),
          2 * (t : ℚ) * telSuffixSum n ρ β γ t := by
      intro t _
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hs_eq]
    -- Convert to indicator sum over `j ∈ Ico 1 ρ` and swap
    have hind : ∀ t ∈ Finset.Icc 1 m,
        ∑ j ∈ (Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ P.δ j ∧ P.δ j ≤ 2 * t),
          2 * (t : ℚ) * telSuffixSum n ρ β γ t =
        ∑ j ∈ Finset.Ico 1 ρ,
          if 2 * t - 1 ≤ P.δ j ∧ P.δ j ≤ 2 * t then 2 * (t : ℚ) * telSuffixSum n ρ β γ t else 0 :=
      fun t _ => Finset.sum_filter _ _
    rw [Finset.sum_congr rfl hind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    by_cases h0 : P.δ j = 0
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      have hfalse : ¬ (2 * t - 1 ≤ 0) := by omega
      simp [hfalse]
    · simp only [h0, ↓reduceIte]
      have hle2m : P.δ j ≤ 2 * m := hδlt j hj.1 hj.2
      set tj := (P.δ j + 1) / 2
      have htj_mem : tj ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr (by omega)
      have hiff : ∀ t ∈ Finset.Icc 1 m, (2 * t - 1 ≤ P.δ j ∧ P.δ j ≤ 2 * t) ↔ t = tj := by
        intro t ht; rw [Finset.mem_Icc] at ht; dsimp only [tj]; omega
      rw [Finset.sum_congr rfl (fun t ht => if_congr (hiff t ht) rfl rfl)]
      rw [Finset.sum_ite_eq' (Finset.Icc 1 m) tj]
      simp [htj_mem]
  -- Combine `∑_{j=1}^{ρ-1} δ_j` and `hreindex`
  have hcombine_j : (∑ j ∈ Finset.Ico 1 ρ, (P.δ j : ℚ)) +
      (∑ j ∈ Finset.Ico 1 ρ,
        if P.δ j = 0 then (0 : ℚ)
        else 2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) =
      ∑ j ∈ Finset.Ico 1 ρ,
        if P.δ j = 0 then (0 : ℚ)
        else (P.δ j : ℚ) +
          2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h0 : P.δ j = 0 <;> simp [h0]
  unfold SinkFreeCorankProfile.totalReset
  rw [Nat.cast_sum, hrange_split]
  linarith [htail_le, hmid_le, hfrankl_comb, hsavings, hswap, hreindex, hcombine_j]

/-- Generic coupled telescoping dual upper bound (`dualUpperBound`). -/
theorem corankProfile_le_dualUpperBound {n : ℕ} (P : SinkFreeCorankProfile n)
    (hn : 4 ≤ n) (ρ β γ : ℕ)
    (hρ1 : 1 ≤ ρ) (hρβ : ρ ≤ β) (hβγ : β ≤ γ) (hγm : γ ≤ (n - 1) / 2)
    (h2γ : (n - 1) / 2 + 2 ≤ 2 * γ)
    (hK : γ * ((n - 1) / 2 - γ + 1) ≤ β * (β + 1))
    (hδρ : 2 * ((n - 1) / 2) < P.δ ρ)
    (hδlt : ∀ j : ℕ, 1 ≤ j → j < ρ → P.δ j ≤ 2 * ((n - 1) / 2)) :
    (P.totalReset : ℚ) ≤ dualUpperBound n ρ β γ := by
  have hcore := corankProfile_telescoping_core P hn ρ β γ hρ1 hρβ hβγ hγm hK hδρ hδlt
  set m := (n - 1) / 2
  set K_nat := γ * (m - γ + 1)
  have hsum_j : ∑ j ∈ Finset.Ico 1 ρ,
      (if P.δ j = 0 then (0 : ℚ)
       else (P.δ j : ℚ) +
         2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
      (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1) := by
    have hpt : ∀ j ∈ Finset.Ico 1 ρ,
        (if P.δ j = 0 then (0 : ℚ)
         else (P.δ j : ℚ) +
           2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
        2 * (K_nat : ℚ) + 2 * (γ : ℚ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      split_ifs with h0
      · positivity
      · have hle2m : P.δ j ≤ 2 * m := hδlt j hj.1 hj.2
        set tj := (P.δ j + 1) / 2
        have hdj_le : (P.δ j : ℚ) ≤ 2 * (tj : ℚ) := by
          exact_mod_cast (show P.δ j ≤ 2 * tj by omega)
        have hwt := two_t_one_add_M_le n ρ β γ tj hρβ (by omega) hβγ hγm h2γ (by omega) (by omega)
        dsimp only at hwt
        linarith
    calc
      ∑ j ∈ Finset.Ico 1 ρ, _ ≤ ∑ _j ∈ Finset.Ico 1 ρ, (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) :=
        Finset.sum_le_sum hpt
      _ = ((ρ - 1 : ℕ) : ℚ) * (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1) := by
        rw [Nat.cast_sub hρ1]; push_cast; ring
  unfold dualUpperBound
  dsimp only at hcore ⊢
  linarith

/-- `k_early = 4` Frankl-refined telescoping dual upper bound (`dualUpperBoundEarly4`),
    used on the finite bridge `159 ≤ n ≤ 842`. -/
theorem corankProfile_le_dualUpperBound_early4 {n : ℕ} (P : SinkFreeCorankProfile n)
    (hn : 10 ≤ n) (ρ β γ : ℕ)
    (hρ5 : 5 ≤ ρ) (hρβ : ρ ≤ β) (hβ9 : 9 ≤ β) (hβγ : β ≤ γ) (hγm : γ ≤ (n - 1) / 2)
    (h2γ : (n - 1) / 2 + 2 ≤ 2 * γ)
    (hK : γ * ((n - 1) / 2 - γ + 1) ≤ β * (β + 1))
    (hδρ : 2 * ((n - 1) / 2) < P.δ ρ)
    (hδlt : ∀ j : ℕ, 1 ≤ j → j < ρ → P.δ j ≤ 2 * ((n - 1) / 2)) :
    (P.totalReset : ℚ) ≤ dualUpperBoundEarly4 n ρ β γ := by
  have hcore := corankProfile_telescoping_core P (by omega) ρ β γ (by omega) hρβ hβγ hγm hK hδρ hδlt
  set m := (n - 1) / 2
  set K_nat := γ * (m - γ + 1)
  have hpart : Finset.Ico 1 ρ = Finset.Ico 1 5 ∪ Finset.Ico 5 ρ := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 5) (Finset.Ico 5 ρ) := by
    rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
  have hsum_early : ∑ j ∈ Finset.Ico 1 5,
      (if P.δ j = 0 then (0 : ℚ)
       else (P.δ j : ℚ) +
         2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
      34 + 36 * (K_nat : ℚ) / (β : ℚ) := by
    have hpt : ∀ j ∈ Finset.Ico 1 5,
        (if P.δ j = 0 then (0 : ℚ)
         else (P.δ j : ℚ) +
           2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
        (((j + 1) * (j + 2) / 2 : ℕ) : ℚ) +
        2 * ((((j + 1) * (j + 2) / 2 + 1) / 2 : ℕ) : ℚ) * ((K_nat : ℚ) / (β : ℚ)) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      split_ifs with h0
      · positivity
      · have hf := P.δ_frankl j (by omega)
        have hfq : (P.δ j : ℚ) ≤ (((j + 1) * (j + 2) / 2 : ℕ) : ℚ) := by exact_mod_cast hf
        set tj := (P.δ j + 1) / 2
        have htj_le : tj ≤ ((j + 1) * (j + 2) / 2 + 1) / 2 := by omega
        have htj_lt8 : tj ≤ 8 := by
          have : (j + 1) * (j + 2) / 2 ≤ 15 := by
            have : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
            rcases this with rfl | rfl | rfl | rfl <;> norm_num
          omega
        have hM := (telSuffixSum_exact n ρ β γ tj hρβ (by omega) hβγ hγm (by omega) (by omega)).2.2 (by omega)
        rw [hM]
        have htj_q : (tj : ℚ) ≤ ((((j + 1) * (j + 2) / 2 + 1) / 2 : ℕ) : ℚ) := by exact_mod_cast htj_le
        have hKβ : (0 : ℚ) ≤ (K_nat : ℚ) / (β : ℚ) := by positivity
        nlinarith
    have hle := Finset.sum_le_sum hpt
    have heval : ∑ j ∈ Finset.Ico 1 5,
        ((((j + 1) * (j + 2) / 2 : ℕ) : ℚ) +
          2 * ((((j + 1) * (j + 2) / 2 + 1) / 2 : ℕ) : ℚ) * ((K_nat : ℚ) / (β : ℚ))) =
        34 + 36 * (K_nat : ℚ) / (β : ℚ) := by
      have hset : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
      rw [hset]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
      norm_num
      ring
    linarith
  have hsum_late : ∑ j ∈ Finset.Ico 5 ρ,
      (if P.δ j = 0 then (0 : ℚ)
       else (P.δ j : ℚ) +
         2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
      (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) := by
    have hpt : ∀ j ∈ Finset.Ico 5 ρ,
        (if P.δ j = 0 then (0 : ℚ)
         else (P.δ j : ℚ) +
           2 * (((P.δ j + 1) / 2 : ℕ) : ℚ) * telSuffixSum n ρ β γ ((P.δ j + 1) / 2)) ≤
        2 * (K_nat : ℚ) + 2 * (γ : ℚ) := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      split_ifs with h0
      · positivity
      · have hle2m : P.δ j ≤ 2 * m := hδlt j (by omega) hj.2
        set tj := (P.δ j + 1) / 2
        have hdj_le : (P.δ j : ℚ) ≤ 2 * (tj : ℚ) := by exact_mod_cast (show P.δ j ≤ 2 * tj by omega)
        have hwt := two_t_one_add_M_le n ρ β γ tj hρβ (by omega) hβγ hγm h2γ (by omega) (by omega)
        dsimp only at hwt
        linarith
    calc
      ∑ j ∈ Finset.Ico 5 ρ, _ ≤ ∑ _j ∈ Finset.Ico 5 ρ, (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) :=
        Finset.sum_le_sum hpt
      _ = ((ρ - 5 : ℕ) : ℚ) * (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) := by
        rw [Nat.cast_sub hρ5]; push_cast; ring
  rw [hpart, Finset.sum_union hdisj] at hcore
  unfold dualUpperBoundEarly4
  dsimp only at hcore ⊢
  linarith

/-! ### Exact 13-Block Geometric Harmonic Bound -/

theorem nine_eighths_pow_13_gt :
    (375 : ℚ) / 86 < (9 / 8 : ℚ) ^ 13 := by
  norm_num

/-- General $N$-block geometric harmonic upper bound over `ℚ`:
    if $\gamma + 1 \le (\frac{9}{8})^N (\beta + 1)$, then
    $\sum_{r = \beta}^{\gamma - 1} \frac{1}{r + 1} \le \frac{N}{8} + \frac{9}{\beta + 1}$. -/
theorem harmonicSum_geometric_bound (β γ N : ℕ) (_hβγ : β ≤ γ)
    (hpow : (γ : ℚ) + 1 ≤ (9 / 8 : ℚ) ^ N * ((β : ℚ) + 1)) :
    harmonicSum β γ ≤ (N : ℚ) / 8 + (9 : ℚ) / ((β : ℚ) + 1) := by
  -- Shift index `u = r + 1 ∈ Ico (β + 1) (γ + 1)`
  have hshift : harmonicSum β γ = ∑ u ∈ Finset.Ico (β + 1) (γ + 1), (1 : ℚ) / (u : ℚ) := by
    unfold harmonicSum
    refine Finset.sum_bij (fun r _ => r + 1)
      (fun r hr => by rw [Finset.mem_Ico] at hr ⊢; omega)
      (fun r₁ _ r₂ _ h => by omega)
      (fun u hu => by rw [Finset.mem_Ico] at hu; exact ⟨u - 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun r _ => by push_cast; rfl)
  rw [hshift]
  let t : ℕ → ℚ := fun k => (9 / 8 : ℚ) ^ k * ((β : ℚ) + 1)
  let a : ℕ → ℕ := fun k => Nat.ceil (t k)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by unfold t; positivity
  have ha_zero : a 0 = β + 1 := by
    dsimp only [a, t]
    simp only [pow_zero, one_mul]
    have : ((β : ℚ) + 1) = ((β + 1 : ℕ) : ℚ) := by push_cast; rfl
    rw [this, Nat.ceil_natCast]
  have ha_mono : ∀ k : ℕ, a k ≤ a (k + 1) := by
    intro k
    apply Nat.ceil_mono
    dsimp only [t]
    rw [pow_succ]
    have hnn : (0 : ℚ) ≤ (9 / 8 : ℚ) ^ k * ((β : ℚ) + 1) := by positivity
    nlinarith
  have ha_end : γ + 1 ≤ a N := by
    have h1 : ((γ + 1 : ℕ) : ℚ) ≤ t N := by push_cast; exact hpow
    have h2 : ((γ + 1 : ℕ) : ℚ) ≤ (a N : ℚ) := le_trans h1 (Nat.le_ceil (t N))
    exact_mod_cast h2
  -- Monotonicity on `Ico (β + 1) (γ + 1) ⊆ Ico (a 0) (a N)`
  have hsub_sum : ∑ u ∈ Finset.Ico (β + 1) (γ + 1), (1 : ℚ) / (u : ℚ) ≤
      ∑ u ∈ Finset.Ico (a 0) (a N), (1 : ℚ) / (u : ℚ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    rw [ha_zero]
    exact Finset.Ico_subset_Ico_right ha_end
  -- Partition `Ico (a 0) (a N)` into blocks `Ico (a k) (a (k + 1))`
  have hblocks : ∀ M : ℕ, ∑ u ∈ Finset.Ico (a 0) (a M), (1 : ℚ) / (u : ℚ) =
      ∑ k ∈ Finset.range M, ∑ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have ha0M : a 0 ≤ a M := by
        clear ih
        induction M with
        | zero => exact le_rfl
        | succ m ih2 => exact le_trans ih2 (ha_mono m)
      have hu : Finset.Ico (a 0) (a (M + 1)) = Finset.Ico (a 0) (a M) ∪ Finset.Ico (a M) (a (M + 1)) := by
        ext u; simp only [Finset.mem_Ico, Finset.mem_union]
        have := ha_mono M; omega
      have hd : Disjoint (Finset.Ico (a 0) (a M)) (Finset.Ico (a M) (a (M + 1))) := by
        rw [Finset.disjoint_left]; intro u h1 h2; simp at h1 h2; omega
      rw [hu, Finset.sum_union hd, ih, Finset.sum_range_succ]
  -- Bound each block `k` by `1 / 8 + (8 / 9)^k / (β + 1)`
  have hblock_le : ∀ k : ℕ,
      ∑ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ) ≤
        1 / 8 + (8 / 9 : ℚ) ^ k / ((β : ℚ) + 1) := by
    intro k
    have hpt : ∀ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ) ≤ (1 : ℚ) / (t k) := by
      intro u hu
      rw [Finset.mem_Ico] at hu
      have htu : t k ≤ (u : ℚ) := le_trans (Nat.le_ceil (t k)) (by exact_mod_cast hu.1)
      exact one_div_le_one_div_of_le (ht_pos k) htu
    have hsum1 : ∑ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ) ≤
        ((a (k + 1) - a k : ℕ) : ℚ) / (t k) := by
      calc
        ∑ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ)
          ≤ ∑ _u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (t k) := Finset.sum_le_sum hpt
        _ = ((a (k + 1) - a k : ℕ) : ℚ) / (t k) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
    have hdiff : ((a (k + 1) - a k : ℕ) : ℚ) ≤ (1 / 8 : ℚ) * t k + 1 := by
      rw [Nat.cast_sub (ha_mono k)]
      have hlo : t k ≤ (a k : ℚ) := Nat.le_ceil (t k)
      have hhi : (a (k + 1) : ℚ) < t (k + 1) + 1 := Nat.ceil_lt_add_one (le_of_lt (ht_pos (k + 1)))
      have htstep : t (k + 1) = (9 / 8 : ℚ) * t k := by
        dsimp only [t]; rw [pow_succ]; ring
      linarith
    have hdiv_le : ((a (k + 1) - a k : ℕ) : ℚ) / (t k) ≤ ((1 / 8 : ℚ) * t k + 1) / (t k) :=
      div_le_div_of_nonneg_right hdiff (le_of_lt (ht_pos k))
    have hsimp : ((1 / 8 : ℚ) * t k + 1) / (t k) = 1 / 8 + (8 / 9 : ℚ) ^ k / ((β : ℚ) + 1) := by
      have htk0 : t k ≠ 0 := ne_of_gt (ht_pos k)
      have hinv : (1 : ℚ) / (t k) = (8 / 9 : ℚ) ^ k / ((β : ℚ) + 1) := by
        dsimp only [t]
        have h98 : ((9 / 8 : ℚ) ^ k) * ((8 / 9 : ℚ) ^ k) = 1 := by
          rw [← mul_pow]; norm_num
        have hβp : (β : ℚ) + 1 ≠ 0 := by positivity
        have hpow0 : (9 / 8 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [hβp, hpow0]
        linarith
      rw [add_div, mul_div_cancel_right₀ _ htk0, hinv]
    linarith
  -- Geometric series `∑_{k = 0}^{N - 1} (8 / 9)^k ≤ 9`
  have hgeom : ∑ k ∈ Finset.range N, (8 / 9 : ℚ) ^ k ≤ 9 := by
    have hmul : ∀ M : ℕ, (1 / 9 : ℚ) * ∑ k ∈ Finset.range M, (8 / 9 : ℚ) ^ k = 1 - (8 / 9 : ℚ) ^ M := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hN := hmul N
    have hnn : (0 : ℚ) ≤ (8 / 9 : ℚ) ^ N := by positivity
    linarith
  have htot : ∑ u ∈ Finset.Ico (a 0) (a N), (1 : ℚ) / (u : ℚ) ≤
      (N : ℚ) / 8 + (9 : ℚ) / ((β : ℚ) + 1) := by
    rw [hblocks N]
    calc
      ∑ k ∈ Finset.range N, ∑ u ∈ Finset.Ico (a k) (a (k + 1)), (1 : ℚ) / (u : ℚ)
        ≤ ∑ k ∈ Finset.range N, (1 / 8 + (8 / 9 : ℚ) ^ k / ((β : ℚ) + 1)) :=
          Finset.sum_le_sum fun k _ => hblock_le k
      _ = (N : ℚ) / 8 + (∑ k ∈ Finset.range N, (8 / 9 : ℚ) ^ k) / ((β : ℚ) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            ← Finset.sum_div]
          ring
      _ ≤ (N : ℚ) / 8 + 9 / ((β : ℚ) + 1) := by
          have hdiv := div_le_div_of_nonneg_right hgeom (by positivity : (0 : ℚ) ≤ (β : ℚ) + 1)
          linarith
  exact le_trans hsub_sum htot

/-- 13-block harmonic bound for $n \ge 159$ and $\lceil n / 9 \rceil + 1 \le \beta \le \lfloor \frac{125 n}{258} \rfloor$:
    $H(\beta, \lfloor \frac{125 n}{258} \rfloor) \le \frac{13}{8} + \frac{9}{\beta + 1}$. -/
theorem harmonicSum_13block_bound (n β : ℕ) (_hn : 159 ≤ n)
    (hβlo : (n + 8) / 9 + 1 ≤ β) (hβhi : β ≤ (125 * n) / 258) :
    harmonicSum β ((125 * n) / 258) ≤ 13 / 8 + 9 / ((β : ℚ) + 1) := by
  refine harmonicSum_geometric_bound β ((125 * n) / 258) 13 hβhi ?_
  have hγle : (((125 * n) / 258 : ℕ) : ℚ) ≤ (125 / 258 : ℚ) * (n : ℚ) := by
    have : ((125 * n) / 258) * 258 ≤ 125 * n := Nat.div_mul_le_self _ _
    have hq : (((125 * n) / 258 : ℕ) : ℚ) * 258 ≤ 125 * (n : ℚ) := by exact_mod_cast this
    linarith
  have hβge : (n : ℚ) / 9 + 2 ≤ (β : ℚ) + 1 := by
    have h9 : n ≤ 9 * ((n + 8) / 9) := by omega
    have h9q : (n : ℚ) ≤ 9 * (((n + 8) / 9 : ℕ) : ℚ) := by exact_mod_cast h9
    have hβq : (((n + 8) / 9 : ℕ) : ℚ) + 1 ≤ (β : ℚ) := by exact_mod_cast hβlo
    linarith
  have h375 : (((125 * n) / 258 : ℕ) : ℚ) + 1 ≤ (375 / 86 : ℚ) * ((β : ℚ) + 1) := by
    linarith
  have h98 := nine_eighths_pow_13_gt
  have hβpos : (0 : ℚ) < (β : ℚ) + 1 := by positivity
  nlinarith

/-- For $n \ge 601$ and $\lceil n / 9 \rceil + 1 \le \beta \le \gamma = \lfloor \frac{125 n}{258} \rfloor$ ($\beta + 1 \ge 69$), $H(\beta, \gamma) \le \frac{13}{8} + \frac{9}{69} = \frac{323}{184}$. -/
theorem harmonicSum_le_323_184 (n β : ℕ) (hn : 601 ≤ n)
    (hβlo : (n + 8) / 9 + 1 ≤ β) (hβhi : β ≤ (125 * n) / 258) :
    harmonicSum β ((125 * n) / 258) ≤ 323 / 184 := by
  have h1 := harmonicSum_13block_bound n β (by omega) hβlo hβhi
  have h69 : (69 : ℚ) ≤ (β : ℚ) + 1 := by
    have : 68 ≤ β := by omega
    exact_mod_cast (show 69 ≤ β + 1 by omega)
  have hdiv : (9 : ℚ) / ((β : ℚ) + 1) ≤ 9 / 69 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) h69
  linarith

/-! ### All Three Analytic Regimes (No-Large-Gap, Regime A, Regime B, Regime C) -/

/-- No-large-gap branch ($\delta_j \le 2 m$ for all $1 \le j \le m$, $n \ge 159$):
    total reset is strictly below $\frac{8257}{49923} n^3$. -/
theorem no_large_gap_bound {n : ℕ} (P : SinkFreeCorankProfile n) (hn : 159 ≤ n)
    (hsmall : ∀ j : ℕ, 1 ≤ j → j ≤ (n - 1) / 2 → P.δ j ≤ 2 * ((n - 1) / 2)) :
    (P.totalReset : ℚ) < shitovConst * (n : ℚ) ^ 3 := by
  set m := (n - 1) / 2
  have hsplit : ∑ j ∈ Finset.range (n - 1), (P.δ j : ℚ) =
      1 + (∑ j ∈ Finset.Ico 1 (m + 1), (P.δ j : ℚ)) +
      (∑ j ∈ Finset.Ico (m + 1) (n - 1), (P.δ j : ℚ)) := by
    have h0 : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h1 : Finset.Ico 1 (n - 1) = Finset.Ico 1 (m + 1) ∪ Finset.Ico (m + 1) (n - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ico 1 (m + 1)) (Finset.Ico (m + 1) (n - 1)) := by
      rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
    rw [h0, Finset.sum_insert (by simp), P.δ_zero, Nat.cast_one, h1, Finset.sum_union hd]
    ring
  have hlo_sum : ∑ j ∈ Finset.Ico 1 (m + 1), (P.δ j : ℚ) ≤ 2 * (m : ℚ) ^ 2 := by
    calc
      ∑ j ∈ Finset.Ico 1 (m + 1), (P.δ j : ℚ)
        ≤ ∑ _j ∈ Finset.Ico 1 (m + 1), (2 * (m : ℚ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          exact_mod_cast hsmall j hj.1 (by omega)
      _ = 2 * (m : ℚ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : m + 1 - 1 = m := by omega
          rw [this]; ring
  have hhi_sum : ∑ j ∈ Finset.Ico (m + 1) (n - 1), (P.δ j : ℚ) ≤
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) / 6 := by
    calc
      ∑ j ∈ Finset.Ico (m + 1) (n - 1), (P.δ j : ℚ)
        ≤ ∑ j ∈ Finset.Ico (m + 1) (n - 1), ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hf := P.δ_frankl j hj.2
          have hpar : (j + 1) * (j + 2) % 2 = 0 := by
            by_cases h : j % 2 = 0
            · have : (j + 2) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
            · have : (j + 1) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
          have : P.δ j * 2 ≤ (j + 1) * (j + 2) := by omega
          have h2 : (P.δ j : ℚ) * 2 ≤ ((j : ℚ) + 1) * ((j : ℚ) + 2) := by exact_mod_cast this
          linarith
      _ = ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) / 6 := by
          have := sum_Ico_frankl_tail n (m + 1) (by omega) (by omega)
          push_cast at this ⊢
          rw [this]; ring
  have hm_hi : 2 * (m : ℚ) ≤ (n : ℚ) - 1 := by
    have : 2 * m + 1 ≤ n := by omega
    have hq : 2 * (m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast this
    linarith
  have hm_lo : (n : ℚ) - 2 ≤ 2 * (m : ℚ) := by
    have : n - 2 ≤ 2 * m := by omega
    have hq : ((n - 2 : ℕ) : ℚ) ≤ 2 * (m : ℚ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at hq
    push_cast at hq
    exact hq
  have hnq : (159 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have h1 : 1 + 2 * (m : ℚ) ^ 2 ≤ (1 / 2 : ℚ) * (n : ℚ) ^ 2 := by nlinarith
  have h2 : ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) / 6 ≤
      (7 / 48 : ℚ) * (n : ℚ) ^ 3 := by
    -- `(m + 1)(m + 2)(m + 3) ≥ (n/2)^3 = n^3 / 8` because `m + 1 ≥ n / 2`!
    have hm1 : (n : ℚ) / 2 ≤ (m : ℚ) + 1 := by linarith
    have hcube : ((n : ℚ) / 2) ^ 3 ≤ ((m : ℚ) + 1) * ((m : ℚ) + 2) * ((m : ℚ) + 3) := by
      have hpos : (0 : ℚ) ≤ (n : ℚ) / 2 := by linarith
      nlinarith [sq_nonneg ((m : ℚ) + 1 - (n : ℚ) / 2)]
    linarith
  have hfinal : (7 / 48 : ℚ) * (n : ℚ) ^ 3 + (1 / 2 : ℚ) * (n : ℚ) ^ 2 < shitovConst * (n : ℚ) ^ 3 := by
    unfold shitovConst
    nlinarith
  unfold SinkFreeCorankProfile.totalReset
  rw [Nat.cast_sum, hsplit]
  linarith

/-- **Regime A ($\gamma < \rho \le m$, $\mu = \mathbf{0}$, $n \ge 159$):**
    proves `totalReset < (15220387 / 103041072) n^3 + (1/2) n^2 < (8257 / 49923) n^3`. -/
theorem regimeA_bound {n : ℕ} (P : SinkFreeCorankProfile n) (hn : 159 ≤ n)
    (ρ : ℕ) (hρgt : (125 * n) / 258 < ρ) (hρm : ρ ≤ (n - 1) / 2)
    (hδlt : ∀ j : ℕ, 1 ≤ j → j < ρ → P.δ j ≤ 2 * ((n - 1) / 2)) :
    (P.totalReset : ℚ) < (15220387 / 103041072 : ℚ) * (n : ℚ) ^ 3 + (1 / 2 : ℚ) * (n : ℚ) ^ 2 ∧
    (15220387 / 103041072 : ℚ) * (n : ℚ) ^ 3 + (1 / 2 : ℚ) * (n : ℚ) ^ 2 <
      shitovConst * (n : ℚ) ^ 3 := by
  set m := (n - 1) / 2
  have hnq : (159 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hsplit : ∑ j ∈ Finset.range (n - 1), (P.δ j : ℚ) =
      1 + (∑ j ∈ Finset.Ico 1 ρ, (P.δ j : ℚ)) +
      (∑ j ∈ Finset.Ico ρ (n - 1), (P.δ j : ℚ)) := by
    have h0 : Finset.range (n - 1) = insert 0 (Finset.Ico 1 (n - 1)) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h1 : Finset.Ico 1 (n - 1) = Finset.Ico 1 ρ ∪ Finset.Ico ρ (n - 1) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hd : Disjoint (Finset.Ico 1 ρ) (Finset.Ico ρ (n - 1)) := by
      rw [Finset.disjoint_left]; intro j a b; simp at a b; omega
    rw [h0, Finset.sum_insert (by simp), P.δ_zero, Nat.cast_one, h1, Finset.sum_union hd]
    ring
  have hlo : ∑ j ∈ Finset.Ico 1 ρ, (P.δ j : ℚ) ≤ 2 * (m : ℚ) * ((ρ : ℚ) - 1) := by
    calc
      ∑ j ∈ Finset.Ico 1 ρ, (P.δ j : ℚ)
        ≤ ∑ _j ∈ Finset.Ico 1 ρ, (2 * (m : ℚ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          exact_mod_cast hδlt j hj.1 hj.2
      _ = ((ρ - 1 : ℕ) : ℚ) * (2 * (m : ℚ)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ = 2 * (m : ℚ) * ((ρ : ℚ) - 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hhi : ∑ j ∈ Finset.Ico ρ (n - 1), (P.δ j : ℚ) ≤
      ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 := by
    calc
      ∑ j ∈ Finset.Ico ρ (n - 1), (P.δ j : ℚ)
        ≤ ∑ j ∈ Finset.Ico ρ (n - 1), ((j : ℚ) + 1) * ((j : ℚ) + 2) / 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hf := P.δ_frankl j hj.2
          have hpar : (j + 1) * (j + 2) % 2 = 0 := by
            by_cases h : j % 2 = 0
            · have : (j + 2) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
            · have : (j + 1) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
          have : P.δ j * 2 ≤ (j + 1) * (j + 2) := by omega
          have h2 : (P.δ j : ℚ) * 2 ≤ ((j : ℚ) + 1) * ((j : ℚ) + 2) := by exact_mod_cast this
          linarith
      _ = ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 :=
          sum_Ico_frankl_tail n ρ (by omega) (by omega)
  have hρ_gt : shitovG * (n : ℚ) < (ρ : ℚ) := by
    have hdiv : 125 * n < 258 * ((125 * n) / 258 + 1) := by omega
    have hle : (125 * n) / 258 + 1 ≤ ρ := by omega
    have hq : (125 : ℚ) * (n : ℚ) < 258 * (ρ : ℚ) := by
      have : 125 * n < 258 * ρ := by nlinarith
      exact_mod_cast this
    unfold shitovG
    linarith
  have hcube : (shitovG * (n : ℚ)) ^ 3 < (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) := by
    have hgn_pos : 0 < shitovG * (n : ℚ) := by unfold shitovG; positivity
    have hpow : (shitovG * (n : ℚ)) ^ 3 < (ρ : ℚ) ^ 3 :=
      pow_lt_pow_left₀ hρ_gt (le_of_lt hgn_pos) (by norm_num)
    have hρpos : (0 : ℚ) < (ρ : ℚ) := by linarith
    have hge : (ρ : ℚ) ^ 3 ≤ (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) := by
      have : (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) - (ρ : ℚ) ^ 3 =
          3 * (ρ : ℚ) ^ 2 + 2 * (ρ : ℚ) := by ring
      nlinarith [sq_nonneg (ρ : ℚ)]
    linarith
  have hquad : 1 + 2 * (m : ℚ) * ((ρ : ℚ) - 1) ≤ (1 / 2 : ℚ) * (n : ℚ) ^ 2 := by
    have hm_le : 2 * (m : ℚ) ≤ (n : ℚ) - 1 := by
      have : 2 * m + 1 ≤ n := by omega
      have hq : 2 * (m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast this
      linarith
    have hρ_le : (ρ : ℚ) ≤ (m : ℚ) := by exact_mod_cast hρm
    nlinarith
  have hcoeff : (1 / 6 : ℚ) - shitovG ^ 3 / 6 = 15220387 / 103041072 := by
    unfold shitovG; norm_num
  constructor
  · unfold SinkFreeCorankProfile.totalReset
    rw [Nat.cast_sum, hsplit]
    have h1 : ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 <
        (15220387 / 103041072 : ℚ) * (n : ℚ) ^ 3 := by
      have : ((n : ℚ) ^ 3 - (shitovG * (n : ℚ)) ^ 3) / 6 =
          ((1 / 6 : ℚ) - shitovG ^ 3 / 6) * (n : ℚ) ^ 3 := by ring
      rw [hcoeff] at this
      linarith
    linarith
  · unfold shitovConst
    nlinarith

/-- Shared exact decomposition of $K = \gamma(m - \gamma + 1) = h n^2 + K_1 n + K_0$
    with $0 \le K_1 \le \frac{367}{516}$ and $-\frac{3}{2} \le K_0 \le 0$. -/
private lemma K_exact_decomp (n : ℕ) (hn : 4 ≤ n) :
    let m := (n - 1) / 2
    let γ := (125 * n) / 258
    let p : ℚ := (n : ℚ) - 1 - 2 * (m : ℚ)
    let α : ℚ := shitovG * (n : ℚ) - (γ : ℚ)
    let K1 : ℚ := shitovG * (1 - p) / 2 + (2 * shitovG - 1 / 2) * α
    let K0 : ℚ := -α * ((1 - p) / 2 + α)
    (0 ≤ p ∧ p ≤ 1) ∧
    (0 ≤ α ∧ α < 1) ∧
    (0 ≤ K1 ∧ K1 ≤ 367 / 516) ∧
    (-3 / 2 ≤ K0 ∧ K0 ≤ 0) ∧
    ((γ * (m - γ + 1) : ℕ) : ℚ) = shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ) + K0 := by
  dsimp only
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  have hγm : γ ≤ m := by omega
  have hp0 : (0 : ℚ) ≤ (n : ℚ) - 1 - 2 * (m : ℚ) := by
    have : 2 * m + 1 ≤ n := by omega
    have hq : 2 * (m : ℚ) + 1 ≤ (n : ℚ) := by exact_mod_cast this
    linarith
  have hp1 : (n : ℚ) - 1 - 2 * (m : ℚ) ≤ 1 := by
    have : n ≤ 2 * m + 2 := by omega
    have hq : (n : ℚ) ≤ 2 * (m : ℚ) + 2 := by exact_mod_cast this
    linarith
  have hα0 : (0 : ℚ) ≤ shitovG * (n : ℚ) - (γ : ℚ) := by
    have : 258 * γ ≤ 125 * n := by omega
    have hq : 258 * (γ : ℚ) ≤ 125 * (n : ℚ) := by exact_mod_cast this
    unfold shitovG; linarith
  have hα1 : shitovG * (n : ℚ) - (γ : ℚ) < 1 := by
    have : 125 * n < 258 * (γ + 1) := by omega
    have hq : 125 * (n : ℚ) < 258 * ((γ : ℚ) + 1) := by exact_mod_cast this
    unfold shitovG; linarith
  refine ⟨⟨hp0, hp1⟩, ⟨hα0, hα1⟩, ?_, ?_, ?_⟩
  · unfold shitovG at hα0 hα1 ⊢
    constructor <;> linarith
  · constructor <;> nlinarith only [hp0, hp1, hα0, hα1]
  · have hcast : ((γ * (m - γ + 1) : ℕ) : ℚ) = (γ : ℚ) * ((m : ℚ) - (γ : ℚ) + 1) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hγm, Nat.cast_one]
    rw [hcast]
    unfold shitovH shitovG
    ring

/-- **Regime B ($1 \le \rho < \beta_0 = \lceil n / 9 \rceil + 1$, $n \ge 601$):**
    exact rational envelope with cubic slack $\frac{4375}{12880134} > \frac{1}{3000}$ and
    strict inequality below $\frac{8257}{49923} n^3 + \frac{1}{5} n^2$. -/
theorem regimeB_analytic_bound (n ρ : ℕ) (hn : 601 ≤ n)
    (hρ1 : 1 ≤ ρ) (hρlt : ρ < (n + 8) / 9 + 1) :
    let β₀ := (n + 8) / 9 + 1
    let γ := (125 * n) / 258
    dualUpperBound n ρ β₀ γ ≤
      (2125931 / 12880134 : ℚ) * (n : ℚ) ^ 3 +
      (9072139 / 55114992 : ℚ) * (n : ℚ) ^ 2 +
      (1797901 / 854496 : ℚ) * (n : ℚ) + (1 / 6 : ℚ) ∧
    (2125931 / 12880134 : ℚ) * (n : ℚ) ^ 3 +
      (9072139 / 55114992 : ℚ) * (n : ℚ) ^ 2 +
      (1797901 / 854496 : ℚ) * (n : ℚ) + (1 / 6 : ℚ) < as24ClosedRat n ∧
    shitovConst - 2125931 / 12880134 = 4375 / 12880134 ∧
    (1 : ℚ) / 3000 < 4375 / 12880134 := by
  dsimp only
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  set β₀ := (n + 8) / 9 + 1
  set K : ℚ := ((γ * (m - γ + 1) : ℕ) : ℚ)
  have hnq : (601 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hH : harmonicSum β₀ γ ≤ 323 / 184 := harmonicSum_le_323_184 n β₀ hn le_rfl (by omega)
  obtain ⟨⟨hp0, hp1⟩, ⟨hα0, hα1⟩, ⟨hK1_0, hK1_hi⟩, ⟨_, hK0_le⟩, hKeq⟩ := K_exact_decomp n (by omega)
  have hK_ub : K ≤ shitovH * (n : ℚ) ^ 2 + (367 / 516 : ℚ) * (n : ℚ) := by
    have : K = shitovH * (n : ℚ) ^ 2 +
        (shitovG * (1 - ((n : ℚ) - 1 - 2 * (m : ℚ))) / 2 +
          (2 * shitovG - 1 / 2) * (shitovG * (n : ℚ) - (γ : ℚ))) * (n : ℚ) +
        (-(shitovG * (n : ℚ) - (γ : ℚ)) * ((1 - ((n : ℚ) - 1 - 2 * (m : ℚ))) / 2 +
          (shitovG * (n : ℚ) - (γ : ℚ)))) := hKeq
    nlinarith
  have hK_nn : (0 : ℚ) ≤ K := by positivity
  -- Bounds on `ρ - 1 < n / 9` and `β₀ ≤ (n + 17) / 9`
  have hρm1_le : (ρ : ℚ) - 1 ≤ (n : ℚ) / 9 := by
    have h1 : 9 * (ρ - 1) ≤ n - 1 := by omega
    have h1q : 9 * ((ρ - 1 : ℕ) : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast h1
    rw [Nat.cast_sub hρ1, Nat.cast_sub (by omega)] at h1q
    push_cast at h1q
    linarith
  have hβ0_le : (β₀ : ℚ) ≤ (n : ℚ) / 9 + 17 / 9 := by
    have h1 : 9 * ((n + 8) / 9) ≤ n + 8 := Nat.mul_div_le (n + 8) 9
    have h1q : 9 * (((n + 8) / 9 : ℕ) : ℚ) ≤ (n : ℚ) + 8 := by exact_mod_cast h1
    have hβq : (β₀ : ℚ) = (((n + 8) / 9 : ℕ) : ℚ) + 1 := by push_cast [β₀]; rfl
    linarith
  -- K-multiplier upper bound
  have hKmul_le : 2 * ((ρ : ℚ) - 1) - ((γ : ℚ) - (β₀ : ℚ)) / 2 + harmonicSum β₀ γ ≤
      (5 / 18 - shitovG / 2) * (n : ℚ) + (13 / 9 + 323 / 184) := by
    linarith
  have hKmul_pos : 0 ≤ (5 / 18 - shitovG / 2) * (n : ℚ) + (13 / 9 + 323 / 184) := by
    unfold shitovG; linarith
  have hK_term : K * (2 * ((ρ : ℚ) - 1) - ((γ : ℚ) - (β₀ : ℚ)) / 2 + harmonicSum β₀ γ) ≤
      (shitovH * (n : ℚ) ^ 2 + (367 / 516 : ℚ) * (n : ℚ)) *
        ((5 / 18 - shitovG / 2) * (n : ℚ) + (13 / 9 + 323 / 184)) := by
    have h1 := mul_le_mul_of_nonneg_left hKmul_le hK_nn
    have h2 := mul_le_mul_of_nonneg_right hK_ub hKmul_pos
    exact le_trans h1 h2
  -- Bound remaining terms
  have h1_ρ : 1 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 ≤ 0 := by
    have hρq : (1 : ℚ) ≤ (ρ : ℚ) := by exact_mod_cast hρ1
    have h6 : (6 : ℚ) ≤ (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) := by
      have hid : (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) - 6 =
          ((ρ : ℚ) - 1) ^ 3 + 6 * ((ρ : ℚ) - 1) ^ 2 + 11 * ((ρ : ℚ) - 1) := by ring
      have hnn : (0 : ℚ) ≤ (ρ : ℚ) - 1 := by linarith
      have hpos : (0 : ℚ) ≤ ((ρ : ℚ) - 1) ^ 3 + 6 * ((ρ : ℚ) - 1) ^ 2 + 11 * ((ρ : ℚ) - 1) := by
        positivity
      linarith
    linarith
  have h2γρ : 2 * (γ : ℚ) * ((ρ : ℚ) - 1) ≤ (2 * shitovG / 9) * (n : ℚ) ^ 2 := by
    have hγle : (γ : ℚ) ≤ shitovG * (n : ℚ) := by linarith
    have hρnn : (0 : ℚ) ≤ (ρ : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (ρ : ℚ) := by exact_mod_cast hρ1
      linarith
    have hγnn : (0 : ℚ) ≤ (γ : ℚ) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hγle hρnn
    have hgn_nn : (0 : ℚ) ≤ shitovG * (n : ℚ) := by unfold shitovG; positivity
    have h2 := mul_le_mul_of_nonneg_left hρm1_le hgn_nn
    linarith [show shitovG * (n : ℚ) * ((n : ℚ) / 9) = (shitovG / 9) * (n : ℚ) ^ 2 by ring]
  have hm_term : -((m : ℚ) * ((m : ℚ) ^ 2 - 1)) / 6 ≤
      -((n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 + 8 * (n : ℚ)) / 48 := by
    have hm_ge : ((n : ℚ) - 2) / 2 ≤ (m : ℚ) := by linarith
    have hdiff : (m : ℚ) * ((m : ℚ) ^ 2 - 1) - (((n : ℚ) - 2) / 2) * ((((n : ℚ) - 2) / 2) ^ 2 - 1) =
        ((m : ℚ) - ((n : ℚ) - 2) / 2) *
          ((m : ℚ) ^ 2 + (m : ℚ) * (((n : ℚ) - 2) / 2) + (((n : ℚ) - 2) / 2) ^ 2 - 1) := by ring
    have ha_ge1 : (1 : ℚ) ≤ ((n : ℚ) - 2) / 2 := by linarith
    have hpos2 : (0 : ℚ) ≤ (m : ℚ) ^ 2 + (m : ℚ) * (((n : ℚ) - 2) / 2) + (((n : ℚ) - 2) / 2) ^ 2 - 1 := by
      have h1 : (0 : ℚ) ≤ (m : ℚ) ^ 2 := sq_nonneg _
      have h2 : (0 : ℚ) ≤ (m : ℚ) * (((n : ℚ) - 2) / 2) := mul_nonneg (by positivity) (by linarith)
      have h3 : (1 : ℚ) ≤ (((n : ℚ) - 2) / 2) ^ 2 := by
        nlinarith only [ha_ge1]
      linarith
    have hmul : (0 : ℚ) ≤ ((m : ℚ) - ((n : ℚ) - 2) / 2) *
        ((m : ℚ) ^ 2 + (m : ℚ) * (((n : ℚ) - 2) / 2) + (((n : ℚ) - 2) / 2) ^ 2 - 1) :=
      mul_nonneg (by linarith) hpos2
    have halg : (((n : ℚ) - 2) / 2) * ((((n : ℚ) - 2) / 2) ^ 2 - 1) / 6 =
        ((n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 + 8 * (n : ℚ)) / 48 := by ring
    linarith [hdiff, hmul, halg]
  have hγ_term : (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2) / 6 ≤
      (shitovG * (n : ℚ)) * (shitovG * (n : ℚ) - 1) * (shitovG * (n : ℚ) - 2) / 6 := by
    have hγ2 : (2 : ℚ) ≤ (γ : ℚ) := by
      have : 2 ≤ γ := by omega
      exact_mod_cast this
    have hγle : (γ : ℚ) ≤ shitovG * (n : ℚ) := by linarith
    have hdiff : (shitovG * (n : ℚ)) * (shitovG * (n : ℚ) - 1) * (shitovG * (n : ℚ) - 2) -
        (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2) =
        (shitovG * (n : ℚ) - (γ : ℚ)) *
          ((shitovG * (n : ℚ) - 1) ^ 2 + (shitovG * (n : ℚ) - 1) * ((γ : ℚ) - 1) + ((γ : ℚ) - 1) ^ 2 - 1) := by
      ring
    have hpos : 0 ≤ (shitovG * (n : ℚ) - 1) ^ 2 + (shitovG * (n : ℚ) - 1) * ((γ : ℚ) - 1) +
        ((γ : ℚ) - 1) ^ 2 - 1 := by
      have h1 : (1 : ℚ) ≤ ((γ : ℚ) - 1) ^ 2 := by nlinarith only [hγ2]
      have h2 : (0 : ℚ) ≤ (shitovG * (n : ℚ) - 1) ^ 2 := sq_nonneg _
      have h3 : (0 : ℚ) ≤ (shitovG * (n : ℚ) - 1) * ((γ : ℚ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hmul := mul_nonneg (show 0 ≤ shitovG * (n : ℚ) - (γ : ℚ) by linarith) hpos
    linarith [hdiff, hmul]
  have hdual_rew : dualUpperBound n ρ β₀ γ =
      (1 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6)
      + 2 * (γ : ℚ) * ((ρ : ℚ) - 1)
      + K * (2 * ((ρ : ℚ) - 1) - ((γ : ℚ) - (β₀ : ℚ)) / 2 + harmonicSum β₀ γ)
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - ((m : ℚ) * ((m : ℚ) ^ 2 - 1)) / 6
      + (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2) / 6 := by
    unfold dualUpperBound
    dsimp only [m, K]
    ring
  have hpoly_id :
      (shitovH * (n : ℚ) ^ 2 + (367 / 516 : ℚ) * (n : ℚ)) *
        ((5 / 18 - shitovG / 2) * (n : ℚ) + (13 / 9 + 323 / 184))
      + (2 * shitovG / 9) * (n : ℚ) ^ 2
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - ((n : ℚ) ^ 3 - 6 * (n : ℚ) ^ 2 + 8 * (n : ℚ)) / 48
      + (shitovG * (n : ℚ)) * (shitovG * (n : ℚ) - 1) * (shitovG * (n : ℚ) - 2) / 6 =
      (2125931 / 12880134 : ℚ) * (n : ℚ) ^ 3 +
      (9072139 / 55114992 : ℚ) * (n : ℚ) ^ 2 +
      (1797901 / 854496 : ℚ) * (n : ℚ) := by
    unfold shitovH shitovG
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [hdual_rew, h1_ρ, h2γρ, hK_term, hm_term, hγ_term, hpoly_id]
  · unfold as24ClosedRat shitovConst
    have hdiff : (0 : ℚ) <
        (8257 / 49923 - 2125931 / 12880134 : ℚ) * (n : ℚ) ^ 3 +
        (1 / 5 - 9072139 / 55114992 : ℚ) * (n : ℚ) ^ 2 -
        (1797901 / 854496 : ℚ) * (n : ℚ) - (1 / 6 : ℚ) := by
      have ht : (0 : ℚ) ≤ (n : ℚ) - 601 := by linarith only [hnq]
      have hid :
          (8257 / 49923 - 2125931 / 12880134 : ℚ) * (n : ℚ) ^ 3 +
          (1 / 5 - 9072139 / 55114992 : ℚ) * (n : ℚ) ^ 2 -
          (1797901 / 854496 : ℚ) * (n : ℚ) - (1 / 6 : ℚ) =
          (4375 / 12880134 : ℚ) * ((n : ℚ) - 601) ^ 3 +
          (7676509771 / 11849723280 : ℚ) * ((n : ℚ) - 601) ^ 2 +
          (9681460555249 / 23699446560 : ℚ) * ((n : ℚ) - 601) +
          (673512110085649 / 7899815520 : ℚ) := by ring
      rw [hid]
      positivity
    linarith only [hdiff]
  · unfold shitovConst; norm_num
  · norm_num

/-- **Regime C ($\beta_0 \le \rho \le \gamma$, $\beta = \rho$, $n \ge 843$):**
    exact cancellation $\partial_\alpha C_2(x_0) = 0$, $C_2(x_0) \le \frac{535243}{3061944} < \frac{1}{5}$,
    and exact SOS remainder bound strictly below $\frac{8257}{49923} n^3 + \frac{1}{5} n^2$. -/
theorem regimeC_analytic_bound (n ρ : ℕ) (hn : 843 ≤ n)
    (hρlo : (n + 8) / 9 + 1 ≤ ρ) (hρhi : ρ ≤ (125 * n) / 258) :
    let γ := (125 * n) / 258
    dualUpperBound n ρ ρ γ ≤
      shitovConst * (n : ℚ) ^ 3 +
      (535243 / 3061944 : ℚ) * (n : ℚ) ^ 2 +
      (14004274475 / 659670912 : ℚ) * (n : ℚ) + 6 ∧
    shitovConst * (n : ℚ) ^ 3 +
      (535243 / 3061944 : ℚ) * (n : ℚ) ^ 2 +
      (14004274475 / 659670912 : ℚ) * (n : ℚ) + 6 < as24ClosedRat n := by
  dsimp only
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  set K : ℚ := ((γ * (m - γ + 1) : ℕ) : ℚ)
  have hnq : (843 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hnpos : (0 : ℚ) < (n : ℚ) := by linarith
  have hH : harmonicSum ρ γ ≤ 323 / 184 := harmonicSum_le_323_184 n ρ (by omega) hρlo hρhi
  obtain ⟨⟨hp0, hp1⟩, ⟨hα0, hα1⟩, ⟨hK1_0, hK1_hi⟩, ⟨_, hK0_le⟩, hKeq⟩ := K_exact_decomp n (by omega)
  set p : ℚ := (n : ℚ) - 1 - 2 * (m : ℚ)
  set α : ℚ := shitovG * (n : ℚ) - (γ : ℚ)
  set K1 : ℚ := shitovG * (1 - p) / 2 + (2 * shitovG - 1 / 2) * α
  set K0 : ℚ := -α * ((1 - p) / 2 + α)
  set x : ℚ := (ρ : ℚ) / (n : ℚ)
  have hρ_eq : (ρ : ℚ) = x * (n : ℚ) := by dsimp only [x]; field_simp [ne_of_gt hnpos]
  have hx_lo : (1 / 9 : ℚ) ≤ x := by
    dsimp only [x]
    rw [div_le_div_iff₀ (by norm_num) hnpos]
    have : n ≤ 9 * ((n + 8) / 9) := by omega
    have hq : (n : ℚ) ≤ 9 * (((n + 8) / 9 : ℕ) : ℚ) := by exact_mod_cast this
    have hρq : (((n + 8) / 9 : ℕ) : ℚ) + 1 ≤ (ρ : ℚ) := by exact_mod_cast hρlo
    linarith
  have hx_hi : x ≤ shitovG := by
    dsimp only [x]
    rw [div_le_iff₀ hnpos]
    have hργ : (ρ : ℚ) ≤ (γ : ℚ) := by exact_mod_cast hρhi
    linarith
  -- Step 1: Replace `harmonicSum ρ γ` by `323 / 184` and drop the non-positive `K0` term
  have hKcoeff_pos : 0 ≤ (5 / 2 : ℚ) * (ρ : ℚ) - (1 / 2 : ℚ) * (γ : ℚ) + (323 / 184 - 2) := by
    have hρn : (1 / 9 : ℚ) * (n : ℚ) ≤ (ρ : ℚ) := by rw [hρ_eq]; nlinarith
    have hγn : (γ : ℚ) ≤ shitovG * (n : ℚ) := by linarith
    unfold shitovG at hγn
    linarith
  have hstep1 : dualUpperBound n ρ ρ γ ≤
      1 + (2 * (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1)
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
      - ((shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) / 2 * ((γ : ℚ) - (ρ : ℚ))
         - (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) * (323 / 184 : ℚ))
      - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 := by
    unfold dualUpperBound
    dsimp only [m]
    have hK_nn : (0 : ℚ) ≤ K := by positivity
    have hHmul : K * harmonicSum ρ γ ≤ K * (323 / 184 : ℚ) := mul_le_mul_of_nonneg_left hH hK_nn
    have hK0mul : K0 * ((5 / 2 : ℚ) * (ρ : ℚ) - (1 / 2 : ℚ) * (γ : ℚ) + (323 / 184 - 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hK0_le hKcoeff_pos
    have hKdef : K = shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ) + K0 := hKeq
    have halg :
        (2 * K + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1) - (K / 2 * ((γ : ℚ) - (ρ : ℚ)) - K * (323 / 184 : ℚ)) -
        ((2 * (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1) -
          ((shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) / 2 * ((γ : ℚ) - (ρ : ℚ)) -
            (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) * (323 / 184 : ℚ))) =
        K0 * ((5 / 2 : ℚ) * (ρ : ℚ) - (1 / 2 : ℚ) * (γ : ℚ) + (323 / 184 - 2)) := by
      rw [hKdef]; ring
    linarith
  -- Step 2: Exact algebraic decomposition around `x₀ = 25/129`, showing `∂_α C₂(x₀) = 0` identically!
  set d : ℚ := x - shitovX0
  set B : ℚ := (5 / 2 : ℚ) * K1 + 2 * shitovG - shitovX0
  have hexact_expand :
      1 + (2 * (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1)
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
      - ((shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) / 2 * ((γ : ℚ) - (ρ : ℚ))
         - (shitovH * (n : ℚ) ^ 2 + K1 * (n : ℚ)) * (323 / 184 : ℚ))
      - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 =
      shitovConst * (n : ℚ) ^ 3
      - (1 / 6 : ℚ) * d ^ 2 * (x + 2 * shitovX0) * (n : ℚ) ^ 3
      + (535243 / 3061944 : ℚ) * (n : ℚ) ^ 2
      - (1 / 16 - shitovG ^ 2 / 4) * (1 - p) * (n : ℚ) ^ 2
      + (B * d - d ^ 2 / 2) * (n : ℚ) ^ 2
      + (K1 * (α / 2 + 323 / 184 - 2) - 2 * shitovG - 2 * α * x - 1 / 6 - x / 3
         + (1 / 12 - (1 + p) ^ 2 / 16) + shitovG * α ^ 2 / 2 + shitovG * α + shitovG / 3) * (n : ℚ)
      + (1 + 2 * α + ((1 + p) ^ 3 - 4 * (1 + p)) / 48 - (α ^ 3 + 3 * α ^ 2 + 2 * α) / 6) := by
    have hm_eq : (m : ℚ) = ((n : ℚ) - 1 - p) / 2 := by dsimp only [p]; ring
    have hγ_eq : (γ : ℚ) = shitovG * (n : ℚ) - α := by dsimp only [α]; ring
    rw [hρ_eq, hm_eq, hγ_eq]
    dsimp only [d, B, K1]
    unfold shitovConst shitovH shitovG shitovX0
    ring
  -- Step 3: Bound every piece cleanly!
  have hp_pen : 0 ≤ (1 / 16 - shitovG ^ 2 / 4) * (1 - p) * (n : ℚ) ^ 2 := by
    have hc : (0 : ℚ) ≤ 1 / 16 - shitovG ^ 2 / 4 := by unfold shitovG; norm_num
    exact mul_nonneg (mul_nonneg hc (by linarith only [hp1])) (sq_nonneg (n : ℚ))
  -- Absorb `B * d * n^2` into `-(1/6) * d^2 * (x + 2 * x0) * n^3` via exact completing the square!
  have ha_cub_le : (193 / 2322 : ℚ) ≤ (1 / 6 : ℚ) * (x + 2 * shitovX0) := by
    unfold shitovX0; linarith only [hx_lo]
  have hB_lo : (0 : ℚ) ≤ B := by dsimp only [B]; unfold shitovG shitovX0; linarith only [hK1_0]
  have hB_hi : B ≤ 2635 / 1032 := by dsimp only [B]; unfold shitovG shitovX0; linarith only [hK1_hi]
  have habsorb :
      -(1 / 6 : ℚ) * d ^ 2 * (x + 2 * shitovX0) * (n : ℚ) ^ 3 + (B * d - d ^ 2 / 2) * (n : ℚ) ^ 2 ≤
      ((2635 / 1032 : ℚ) ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) := by
    have hcub : (193 / 2322 : ℚ) * d ^ 2 * (n : ℚ) ^ 3 ≤
        (1 / 6 : ℚ) * d ^ 2 * (x + 2 * shitovX0) * (n : ℚ) ^ 3 := by
      have hd2n3 : 0 ≤ d ^ 2 * (n : ℚ) ^ 3 := by positivity
      have hm := mul_le_mul_of_nonneg_right ha_cub_le hd2n3
      linarith only [hm, show (1 / 6 : ℚ) * (x + 2 * shitovX0) * (d ^ 2 * (n : ℚ) ^ 3) =
          (1 / 6 : ℚ) * d ^ 2 * (x + 2 * shitovX0) * (n : ℚ) ^ 3 by ring,
        show (193 / 2322 : ℚ) * (d ^ 2 * (n : ℚ) ^ 3) =
          (193 / 2322 : ℚ) * d ^ 2 * (n : ℚ) ^ 3 by ring]
    have hsq : 0 ≤ (n : ℚ) * (2 * (193 / 2322 : ℚ) * (n : ℚ) * d - B) ^ 2 / (4 * (193 / 2322 : ℚ)) := by
      positivity
    have hcs_id :
        -(193 / 2322 : ℚ) * d ^ 2 * (n : ℚ) ^ 3 + B * d * (n : ℚ) ^ 2 =
        (B ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) -
          (n : ℚ) * (2 * (193 / 2322 : ℚ) * (n : ℚ) * d - B) ^ 2 / (4 * (193 / 2322 : ℚ)) := by
      ring
    have hBsq : B ^ 2 ≤ (2635 / 1032 : ℚ) ^ 2 := by nlinarith only [hB_lo, hB_hi]
    have hBsq_n : (B ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) ≤
        ((2635 / 1032 : ℚ) ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) := by
      have hc : (0 : ℚ) ≤ (n : ℚ) / (4 * (193 / 2322 : ℚ)) := by positivity
      have hm := mul_le_mul_of_nonneg_right hBsq hc
      linarith only [hm,
        show B ^ 2 * ((n : ℚ) / (4 * (193 / 2322 : ℚ))) =
          (B ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) by ring,
        show (2635 / 1032 : ℚ) ^ 2 * ((n : ℚ) / (4 * (193 / 2322 : ℚ))) =
          ((2635 / 1032 : ℚ) ^ 2 / (4 * (193 / 2322 : ℚ))) * (n : ℚ) by ring]
    have hdn : 0 ≤ (d ^ 2 / 2) * (n : ℚ) ^ 2 := by positivity
    have halg : (B * d - d ^ 2 / 2) * (n : ℚ) ^ 2 =
        B * d * (n : ℚ) ^ 2 - (d ^ 2 / 2) * (n : ℚ) ^ 2 := by ring
    linarith only [hcub, hsq, hcs_id, hBsq_n, hdn, halg]
  have hlin_ub :
      K1 * (α / 2 + 323 / 184 - 2) - 2 * shitovG - 2 * α * x - 1 / 6 - x / 3
        + (1 / 12 - (1 + p) ^ 2 / 16) + shitovG * α ^ 2 / 2 + shitovG * α + shitovG / 3 ≤
      (367 / 516 : ℚ) * (1 / 2 + 323 / 184 - 2) - 2 * shitovG - 1 / 6 - 1 / 27
        + 1 / 48 + shitovG * (11 / 6) := by
    have hK1_term : K1 * (α / 2 + 323 / 184 - 2) ≤ (367 / 516 : ℚ) * (1 / 2 + 323 / 184 - 2) := by
      have h1 : α / 2 + 323 / 184 - 2 ≤ 1 / 2 + 323 / 184 - 2 := by linarith only [hα1]
      have h2 : 0 ≤ (1 / 2 + 323 / 184 - 2 : ℚ) := by norm_num
      exact le_trans (mul_le_mul_of_nonneg_left h1 hK1_0) (mul_le_mul_of_nonneg_right hK1_hi h2)
    have hαx : 0 ≤ 2 * α * x := by nlinarith only [hα0, hx_lo]
    have hp_sq : (1 : ℚ) ≤ (1 + p) ^ 2 := by nlinarith only [hp0]
    have hα_sq : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
    have hg_pos : (0 : ℚ) < shitovG := by unfold shitovG; norm_num
    have hg1 : shitovG * α ^ 2 / 2 ≤ shitovG / 2 := by nlinarith only [hg_pos, hα_sq]
    have hg2 : shitovG * α ≤ shitovG := by nlinarith only [hg_pos, hα1]
    linarith only [hK1_term, hαx, hp_sq, hx_lo, hg1, hg2]
  have hc1_cmp :
      ((367 / 516 : ℚ) * (1 / 2 + 323 / 184 - 2) - 2 * shitovG - 1 / 6 - 1 / 27
        + 1 / 48 + shitovG * (11 / 6)) +
      (2635 / 1032 : ℚ) ^ 2 / (4 * (193 / 2322 : ℚ)) ≤ 14004274475 / 659670912 := by
    unfold shitovG; norm_num
  have hconst_ub :
      1 + 2 * α + ((1 + p) ^ 3 - 4 * (1 + p)) / 48 - (α ^ 3 + 3 * α ^ 2 + 2 * α) / 6 ≤ 6 := by
    have h1 : (1 + p) ^ 3 - 4 * (1 + p) ≤ 0 := by
      have : (1 + p) ^ 3 - 4 * (1 + p) = (1 + p) * ((1 + p) - 2) * ((1 + p) + 2) := by ring
      rw [this]
      have ha : 0 ≤ 1 + p := by linarith only [hp0]
      have hb : (1 + p) - 2 ≤ 0 := by linarith only [hp1]
      have hc : 0 ≤ (1 + p) + 2 := by linarith only [hp0]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha hb) hc
    have h2 : 0 ≤ α ^ 3 + 3 * α ^ 2 + 2 * α := by positivity
    linarith only [hα1, h1, h2]
  constructor
  · rw [hexact_expand] at hstep1
    have hlin_n : (K1 * (α / 2 + 323 / 184 - 2) - 2 * shitovG - 2 * α * x - 1 / 6 - x / 3
        + (1 / 12 - (1 + p) ^ 2 / 16) + shitovG * α ^ 2 / 2 + shitovG * α + shitovG / 3) * (n : ℚ) ≤
        ((367 / 516 : ℚ) * (1 / 2 + 323 / 184 - 2) - 2 * shitovG - 1 / 6 - 1 / 27
          + 1 / 48 + shitovG * (11 / 6)) * (n : ℚ) :=
      mul_le_mul_of_nonneg_right hlin_ub (le_of_lt hnpos)
    have hc1_n := mul_le_mul_of_nonneg_right hc1_cmp (le_of_lt hnpos)
    linarith only [hstep1, hp_pen, habsorb, hlin_n, hc1_n, hconst_ub]
  · unfold as24ClosedRat
    have ht : (0 : ℚ) ≤ (n : ℚ) - 843 := by linarith only [hnq]
    have hpos_quad : (0 : ℚ) <
        (1 / 5 - 535243 / 3061944 : ℚ) * (n : ℚ) ^ 2 -
        (14004274475 / 659670912 : ℚ) * (n : ℚ) - 6 := by
      have hid :
          (1 / 5 - 535243 / 3061944 : ℚ) * (n : ℚ) ^ 2 -
          (14004274475 / 659670912 : ℚ) * (n : ℚ) - 6 =
          (385729 / 15309720 : ℚ) * ((n : ℚ) - 843) ^ 2 +
          (3013822354691 / 141829246080 : ℚ) * ((n : ℚ) - 843) +
          (124261138363 / 47276415360 : ℚ) := by ring
      rw [hid]
      positivity
    linarith only [hpos_quad]

/-! ### Exact Unimodal Finite Bridge $159 \le n \le 842$ (Pure Kernel, Zero `native_decide`) -/

/-- Structural 9-step binary search for the unique `r0 ∈ [0, 512)` with
    `r0 * (r0 + 1) ≤ T < (r0 + 1) * (r0 + 2)` (reduces directly in kernel `decide`). -/
def binSearchTri (T : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * (mid + 1) ≤ T then binSearchTri T fuel mid hi
    else binSearchTri T fuel lo mid

/-- Candidate unimodal peak index `r0` for `T = 5 K + 4 γ`. -/
def unimodalR0 (n : ℕ) : ℕ :=
  let m := (n - 1) / 2
  let γ := (125 * n) / 258
  let K := γ * (m - γ + 1)
  binSearchTri (5 * K + 4 * γ) 9 0 512

/-- Exact unimodal maximizer $\rho^*(n)$ on `159 ≤ n ≤ 842` of the Regime C upper envelope
    `U_const` (which replaces both the harmonic sum and the reciprocal term in
    `dualUpperBoundEarly4` with bounds fixed at `b0`). -/
def unimodalRhoStar (n : ℕ) : ℕ :=
  let γ := (125 * n) / 258
  let b0 := (n + 8) / 9 + 1
  max b0 (min γ (unimodalR0 n))

/-- Exact integer cross-multiplied check for `U_early4(n, ρ, β) ≤ as24ClosedRat n` with
    13-block harmonic bound `H ≤ (13 * b0 + 85) / (8 * (b0 + 1))`. -/
def checkBridgePair (n ρ β : ℕ) : Bool :=
  let m := (n - 1) / 2
  let γ := (125 * n) / 258
  let K := γ * (m - γ + 1)
  let b0 := (n + 8) / 9 + 1
  let topSave := (m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) / 6
  let pfRaw := (n * n * n - n) / 6
  let d := 8 * b0 * (b0 + 1)
  let lhs := 249615 * (d * (35 + (2 * K + 2 * γ) * (ρ - 5) + pfRaw) +
      288 * (b0 + 1) * K + b0 * K * (13 * b0 + 85))
  let rhs := d * (41285 * n * n * n + 49923 * n * n) +
      249615 * (d * (ρ * (ρ + 1) * (ρ + 2) / 6 + topSave) + 4 * b0 * (b0 + 1) * K * (γ - β))
  decide (lhs ≤ rhs)

/-- Complete per-$n$ certificate for $159 \le n \le 842$. -/
def checkBridgeN (n : ℕ) : Bool :=
  let m := (n - 1) / 2
  let γ := (125 * n) / 258
  let K := γ * (m - γ + 1)
  let b0 := (n + 8) / 9 + 1
  let T := 5 * K + 4 * γ
  let r0 := unimodalR0 n
  let rstar := unimodalRhoStar n
  decide (r0 * (r0 + 1) ≤ T) &&
  decide (T < (r0 + 1) * (r0 + 2)) &&
  decide (K ≤ b0 * (b0 + 1)) &&
  decide (b0 * (b0 + 1) ≤ 4 * K + 4 * γ) &&
  checkBridgePair n (b0 - 1) b0 &&
  checkBridgePair n rstar rstar

/-- Shallow two-level boolean quantifier over `[0, outer * inner)` (keeps kernel `decide` depth `≤ 32`). -/
def allGrid (outer inner : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range outer).all fun b =>
    (List.range inner).all fun j => f (b * inner + j)

private lemma allGrid_true {outer inner : ℕ} {f : ℕ → Bool}
    (h : allGrid outer inner f = true) (k : ℕ) (hk : k < outer * inner) (hi : 0 < inner) :
    f k = true := by
  unfold allGrid at h
  have hb : k / inner < outer := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hj : k % inner < inner := Nat.mod_lt k hi
  have h1 := List.all_eq_true.mp h (k / inner) (List.mem_range.mpr hb)
  have h2 := List.all_eq_true.mp h1 (k % inner) (List.mem_range.mpr hj)
  have heq : (k / inner) * inner + k % inner = k := by
    rw [mul_comm]; exact Nat.div_add_mod k inner
  rwa [heq] at h2

lemma bridge_all_684_pass :
    allGrid 22 32 (fun k => if k < 684 then checkBridgeN (159 + k) else true) = true := by
  decide

private lemma six_dvd_topSave (m γ : ℕ) (hγ2 : 2 ≤ γ) (hγm : γ ≤ m) :
    6 ∣ (m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) := by
  have h1 : m * (m * m - 1) = (m - 1) * m * (m + 1) := by
    zify [show 1 ≤ m by omega, show 1 ≤ m * m by nlinarith]; ring
  have h2 : γ * (γ - 1) * (γ - 2) = (γ - 2) * (γ - 1) * γ := by ring
  have hd1 : 6 ∣ m * (m * m - 1) := by
    rw [h1]
    have := six_dvd_tri_triple (m - 1)
    have hm1 : m - 1 + 1 = m := by omega
    have hm2 : m - 1 + 2 = m + 1 := by omega
    rwa [hm1, hm2] at this
  have hd2 : 6 ∣ γ * (γ - 1) * (γ - 2) := by
    rw [h2]
    have := six_dvd_tri_triple (γ - 2)
    have hγ1 : γ - 2 + 1 = γ - 1 := by omega
    have hγ2' : γ - 2 + 2 = γ := by omega
    rwa [hγ1, hγ2'] at this
  exact Nat.dvd_sub hd1 hd2

/-- Soundness of `checkBridgePair`: implies the constant-harmonic `k_early = 4` upper bound
    is `≤ as24ClosedRat n`. -/
private lemma bridgePair_sound (n ρ β : ℕ) (hn : 159 ≤ n) (hρ5 : 5 ≤ ρ)
    (hβγ : β ≤ (125 * n) / 258)
    (hcheck : checkBridgePair n ρ β = true) :
    let m := (n - 1) / 2
    let γ := (125 * n) / 258
    let K : ℚ := ((γ * (m - γ + 1) : ℕ) : ℚ)
    let b0 := (n + 8) / 9 + 1
    1 + (2 * K + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) + 34 + 36 * K / (b0 : ℚ)
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
      - (K / 2 * ((γ : ℚ) - (β : ℚ)) - K * (13 / 8 + 9 / ((b0 : ℚ) + 1)))
      - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 ≤
    as24ClosedRat n := by
  dsimp only
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  set K_nat := γ * (m - γ + 1)
  set b0 := (n + 8) / 9 + 1
  unfold checkBridgePair at hcheck
  simp only [decide_eq_true_eq] at hcheck
  have hle_q :
      (249615 : ℚ) * ((8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) *
        (35 + (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ - 5 : ℕ) : ℚ) +
          (((n * n * n - n) / 6 : ℕ) : ℚ))
        + 288 * ((b0 : ℚ) + 1) * (K_nat : ℚ)
        + (b0 : ℚ) * (K_nat : ℚ) * (13 * (b0 : ℚ) + 85)) ≤
      (8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) * (41285 * (n : ℚ) ^ 3 + 49923 * (n : ℚ) ^ 2) +
      (249615 : ℚ) * ((8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) *
        (((ρ * (ρ + 1) * (ρ + 2) / 6 : ℕ) : ℚ) +
          (((m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) / 6 : ℕ) : ℚ))
        + 4 * (b0 : ℚ) * ((b0 : ℚ) + 1) * (K_nat : ℚ) * ((γ - β : ℕ) : ℚ)) := by
    have hq : ((249615 * (8 * b0 * (b0 + 1) * (35 + (2 * K_nat + 2 * γ) * (ρ - 5) + (n * n * n - n) / 6) +
        288 * (b0 + 1) * K_nat + b0 * K_nat * (13 * b0 + 85)) : ℕ) : ℚ) ≤
        ((8 * b0 * (b0 + 1) * (41285 * n * n * n + 49923 * n * n) +
        249615 * (8 * b0 * (b0 + 1) * (ρ * (ρ + 1) * (ρ + 2) / 6 +
          (m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) / 6) +
          4 * b0 * (b0 + 1) * K_nat * (γ - β)) : ℕ) : ℚ) := by
      exact_mod_cast hcheck
    push_cast at hq
    linarith [show (n : ℚ) * (n : ℚ) * (n : ℚ) = (n : ℚ) ^ 3 by ring,
              show (n : ℚ) * (n : ℚ) = (n : ℚ) ^ 2 by ring]
  -- Exact division casts (all divisible by `6`!)
  have hpf_eq : (((n * n * n - n) / 6 : ℕ) : ℚ) = ((n : ℚ) ^ 3 - (n : ℚ)) / 6 := by
    have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
    have h3 : n * n * n = n ^ 3 := by ring
    rw [h3]
    have hq : (6 : ℚ) * (((n ^ 3 - n) / 6 : ℕ) : ℚ) = ((n ^ 3 - n : ℕ) : ℚ) := by exact_mod_cast h6
    rw [Nat.cast_sub (show n ≤ n ^ 3 by nlinarith)] at hq
    push_cast at hq
    linarith
  have hρ_eq : (((ρ * (ρ + 1) * (ρ + 2) / 6 : ℕ) : ℚ)) =
      (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 := by
    have h6 : 6 * (ρ * (ρ + 1) * (ρ + 2) / 6) = ρ * (ρ + 1) * (ρ + 2) :=
      Nat.mul_div_cancel' (six_dvd_tri_triple ρ)
    have hq : (6 : ℚ) * ((ρ * (ρ + 1) * (ρ + 2) / 6 : ℕ) : ℚ) = ((ρ * (ρ + 1) * (ρ + 2) : ℕ) : ℚ) := by
      exact_mod_cast h6
    push_cast at hq
    linarith
  have htop_eq : (((m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) / 6 : ℕ) : ℚ) =
      ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6 := by
    have hγ2 : 2 ≤ γ := by omega
    have hγm : γ ≤ m := by omega
    have h6 := Nat.mul_div_cancel' (six_dvd_topSave m γ hγ2 hγm)
    have hq : (6 : ℚ) * (((m * (m * m - 1) - γ * (γ - 1) * (γ - 2)) / 6 : ℕ) : ℚ) =
        ((m * (m * m - 1) - γ * (γ - 1) * (γ - 2) : ℕ) : ℚ) := by exact_mod_cast h6
    have hle_sub : γ * (γ - 1) * (γ - 2) ≤ m * (m * m - 1) := by
      have h1 : m * (m * m - 1) = (m - 1) * m * (m + 1) := by
        zify [show 1 ≤ m by omega, show 1 ≤ m * m by nlinarith]; ring
      rw [h1]
      have hmul : (γ - 2) * (γ - 1) * γ ≤ (m - 1) * m * (m + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      linarith only [hmul, show γ * (γ - 1) * (γ - 2) = (γ - 2) * (γ - 1) * γ by ring]
    have hm1 : 1 ≤ m * m := by
      have : 1 ≤ m := by omega
      exact Nat.mul_le_mul this this
    have hγ1 : 1 ≤ γ := by omega
    rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub hm1,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hγ1, Nat.cast_sub hγ2] at hq
    push_cast at hq
    linarith only [hq, show (m : ℚ) * (m : ℚ) = (m : ℚ) ^ 2 by ring]
  have hsub_ρ : ((ρ - 5 : ℕ) : ℚ) = (ρ : ℚ) - 5 := by rw [Nat.cast_sub hρ5]; simp
  have hsub_γβ : ((γ - β : ℕ) : ℚ) = (γ : ℚ) - (β : ℚ) := by rw [Nat.cast_sub hβγ]
  rw [hpf_eq, hρ_eq, htop_eq, hsub_ρ, hsub_γβ] at hle_q
  rw [as24ClosedRat_eq_div]
  have hb0_pos : (0 : ℚ) < (b0 : ℚ) := by positivity
  have hb01_pos : (0 : ℚ) < (b0 : ℚ) + 1 := by positivity
  have hd_pos : (0 : ℚ) < 249615 * (8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) := by positivity
  have hgoal_mul :
      (1 + (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) + 34 + 36 * (K_nat : ℚ) / (b0 : ℚ)
        + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
        - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
        - ((K_nat : ℚ) / 2 * ((γ : ℚ) - (β : ℚ)) - (K_nat : ℚ) * (13 / 8 + 9 / ((b0 : ℚ) + 1)))
        - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6) *
      (249615 * (8 * (b0 : ℚ) * ((b0 : ℚ) + 1))) ≤
      (((41285 * n ^ 3 + 49923 * n ^ 2 : ℕ) : ℚ) / 249615) *
      (249615 * (8 * (b0 : ℚ) * ((b0 : ℚ) + 1))) := by
    have hb00 : (b0 : ℚ) ≠ 0 := ne_of_gt hb0_pos
    have hb010 : (b0 : ℚ) + 1 ≠ 0 := ne_of_gt hb01_pos
    have hL :
        (1 + (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) + 34 + 36 * (K_nat : ℚ) / (b0 : ℚ)
          + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
          - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
          - ((K_nat : ℚ) / 2 * ((γ : ℚ) - (β : ℚ)) - (K_nat : ℚ) * (13 / 8 + 9 / ((b0 : ℚ) + 1)))
          - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6) *
        (249615 * (8 * (b0 : ℚ) * ((b0 : ℚ) + 1))) =
        (249615 : ℚ) * ((8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) *
          (35 + (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((ρ : ℚ) - 5) + ((n : ℚ) ^ 3 - (n : ℚ)) / 6)
          + 288 * ((b0 : ℚ) + 1) * (K_nat : ℚ)
          + (b0 : ℚ) * (K_nat : ℚ) * (13 * (b0 : ℚ) + 85)) -
        (249615 : ℚ) * ((8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) *
          ((ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 +
            ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6)
          + 4 * (b0 : ℚ) * ((b0 : ℚ) + 1) * (K_nat : ℚ) * ((γ : ℚ) - (β : ℚ))) := by
      field_simp [hb00, hb010]
      ring
    have hR :
        (((41285 * n ^ 3 + 49923 * n ^ 2 : ℕ) : ℚ) / 249615) *
        (249615 * (8 * (b0 : ℚ) * ((b0 : ℚ) + 1))) =
        (8 * (b0 : ℚ) * ((b0 : ℚ) + 1)) * (41285 * (n : ℚ) ^ 3 + 49923 * (n : ℚ) ^ 2) := by
      push_cast; ring
    linarith only [hle_q, hL, hR]
  exact le_of_mul_le_mul_right hgoal_mul hd_pos

private lemma le_of_step_inc (f : ℕ → ℚ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ r : ℕ, a ≤ r → r < b → f r ≤ f (r + 1)) : f a ≤ f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : f a ≤ f (a + d) := ih (by omega) (fun r h1 h2 => hstep r h1 (by omega))
    have h2 : f (a + d) ≤ f (a + d + 1) := hstep (a + d) (by omega) (by omega)
    have : a + (d + 1) = a + d + 1 := by omega
    rw [this]
    exact le_trans h1 h2

private lemma le_of_step_dec (f : ℕ → ℚ) (a b : ℕ) (hab : a ≤ b)
    (hstep : ∀ r : ℕ, a ≤ r → r < b → f (r + 1) ≤ f r) : f b ≤ f a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : f (a + d) ≤ f a := ih (by omega) (fun r h1 h2 => hstep r h1 (by omega))
    have h2 : f (a + d + 1) ≤ f (a + d) := hstep (a + d) (by omega) (by omega)
    have : a + (d + 1) = a + d + 1 := by omega
    rw [this]
    exact le_trans h2 h1

/-- **Finite bridge $159 \le n \le 842$:**
    proves unconditionally for every $159 \le n \le 842$ and every `5 ≤ ρ ≤ γ` that
    `dualUpperBoundEarly4 n ρ (max ρ β₀) γ ≤ as24ClosedRat n` via exact unimodality
    and pure-kernel integer cross-multiplication (`bridge_all_684_pass`). -/
theorem finite_bridge_159_to_842 (n ρ : ℕ) (hn1 : 159 ≤ n) (hn2 : n ≤ 842)
    (hρ5 : 5 ≤ ρ) (hργ : ρ ≤ (125 * n) / 258) :
    let β₀ := (n + 8) / 9 + 1
    let γ := (125 * n) / 258
    (γ * ((n - 1) / 2 - γ + 1) ≤ β₀ * (β₀ + 1)) ∧
    dualUpperBoundEarly4 n ρ (max ρ β₀) γ ≤ as24ClosedRat n := by
  dsimp only
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  set K_nat := γ * (m - γ + 1)
  set b0 := (n + 8) / 9 + 1
  have hcheckN : checkBridgeN n = true := by
    have h := allGrid_true bridge_all_684_pass (n - 159) (by omega) (by omega)
    simp only [show n - 159 < 684 by omega, ↓reduceIte, show 159 + (n - 159) = n by omega] at h
    exact h
  unfold checkBridgeN at hcheckN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheckN
  obtain ⟨⟨⟨⟨⟨hr0_lo, hr0_hi⟩, hK_feas⟩, hB_mono⟩, hcheckB⟩, hcheckC⟩ := hcheckN
  refine ⟨hK_feas, ?_⟩
  let U_const : ℕ → ℕ → ℚ := fun r b =>
    1 + (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) * ((r : ℚ) - 5) + 34 + 36 * (K_nat : ℚ) / (b0 : ℚ)
      + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
      - (r : ℚ) * ((r : ℚ) + 1) * ((r : ℚ) + 2) / 6
      - ((K_nat : ℚ) / 2 * ((γ : ℚ) - (b : ℚ)) - (K_nat : ℚ) * (13 / 8 + 9 / ((b0 : ℚ) + 1)))
      - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6
  have hle_const : dualUpperBoundEarly4 n ρ (max ρ b0) γ ≤ U_const ρ (max ρ b0) := by
    unfold dualUpperBoundEarly4
    dsimp only [U_const, m, γ, K_nat]
    have hβ_ge : b0 ≤ max ρ b0 := le_max_right ρ b0
    have hβ_le : max ρ b0 ≤ γ := max_le hργ (by omega)
    have hH1 := harmonicSum_13block_bound n (max ρ b0) hn1 hβ_ge hβ_le
    have hH2 : (9 : ℚ) / ((max ρ b0 : ℕ) + 1 : ℚ) ≤ 9 / ((b0 : ℚ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast (show b0 + 1 ≤ max ρ b0 + 1 by omega))
    have h36 : 36 * (K_nat : ℚ) / ((max ρ b0 : ℕ) : ℚ) ≤ 36 * (K_nat : ℚ) / (b0 : ℚ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hβ_ge)
    have hKnn : (0 : ℚ) ≤ (K_nat : ℚ) := by positivity
    have hHmul : (K_nat : ℚ) * harmonicSum (max ρ b0) γ ≤
        (K_nat : ℚ) * (13 / 8 + 9 / ((b0 : ℚ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hKnn
    linarith
  refine le_trans hle_const ?_
  by_cases hregB : ρ < b0
  · have hmax_eq : max ρ b0 = b0 := max_eq_right (by omega)
    rw [hmax_eq]
    have hinc : ∀ r : ℕ, r < b0 - 1 → U_const r b0 ≤ U_const (r + 1) b0 := by
      intro r hr
      dsimp only [U_const]
      have hdiff : U_const (r + 1) b0 - U_const r b0 =
          (2 * (K_nat : ℚ) + 2 * (γ : ℚ)) - ((r : ℚ) + 1) * ((r : ℚ) + 2) / 2 := by
        dsimp only [U_const]; push_cast; ring
      have hquad : (r + 1) * (r + 2) ≤ b0 * (b0 + 1) := Nat.mul_le_mul (by omega) (by omega)
      have hquad_q : ((r : ℚ) + 1) * ((r : ℚ) + 2) ≤ 4 * (K_nat : ℚ) + 4 * (γ : ℚ) := by
        exact_mod_cast le_trans hquad hB_mono
      dsimp only [U_const] at hdiff
      linarith
    have hle_b0m1 : U_const ρ b0 ≤ U_const (b0 - 1) b0 :=
      le_of_step_inc (fun r => U_const r b0) ρ (b0 - 1) (by omega) (fun r _ hr => hinc r hr)
    exact le_trans hle_b0m1 (bridgePair_sound n (b0 - 1) b0 hn1 (by omega) (by omega) hcheckB)
  · have hmax_eq : max ρ b0 = ρ := max_eq_left (by omega)
    rw [hmax_eq]
    set T := 5 * K_nat + 4 * γ
    set r0 := unimodalR0 n
    set rstar := unimodalRhoStar n
    have hrstar_def : rstar = max b0 (min γ r0) := rfl
    have hr0_bounds : r0 * (r0 + 1) ≤ T ∧ T < (r0 + 1) * (r0 + 2) := ⟨hr0_lo, hr0_hi⟩
    have hstep_diff : ∀ r : ℕ, U_const (r + 1) (r + 1) - U_const r r =
        ((T : ℚ) - ((r : ℚ) + 1) * ((r : ℚ) + 2)) / 2 := by
      intro r
      dsimp only [U_const, T]
      push_cast
      ring
    have hup : ∀ r : ℕ, b0 ≤ r → r < rstar → U_const r r ≤ U_const (r + 1) (r + 1) := by
      intro r hbr hr
      have hr_lt_r0 : r < r0 := by omega
      have hle_T : (r + 1) * (r + 2) ≤ T :=
        le_trans (Nat.mul_le_mul (by omega) (by omega)) hr0_bounds.1
      have hle_Tq : ((r : ℚ) + 1) * ((r : ℚ) + 2) ≤ (T : ℚ) := by exact_mod_cast hle_T
      have hd := hstep_diff r
      linarith only [hd, hle_Tq]
    have hdown : ∀ r : ℕ, rstar ≤ r → r < γ → U_const (r + 1) (r + 1) ≤ U_const r r := by
      intro r hrr hrγ
      have hr0_le : r0 ≤ r := by omega
      have hgt_T : T < (r + 1) * (r + 2) :=
        lt_of_lt_of_le hr0_bounds.2 (Nat.mul_le_mul (by omega) (by omega))
      have hgt_Tq : (T : ℚ) < ((r : ℚ) + 1) * ((r : ℚ) + 2) := by exact_mod_cast hgt_T
      have hd := hstep_diff r
      linarith only [hd, hgt_Tq]
    have hle_rstar : U_const ρ ρ ≤ U_const rstar rstar := by
      by_cases hle : ρ ≤ rstar
      · exact le_of_step_inc (fun r => U_const r r) ρ rstar hle
          (fun r h1 h2 => hup r (by omega) h2)
      · exact le_of_step_dec (fun r => U_const r r) rstar ρ (by omega)
          (fun r h1 h2 => hdown r h1 (by omega))
    have hrstar_ge5 : 5 ≤ rstar := by omega
    have hrstar_leγ : rstar ≤ γ := by omega
    exact le_trans hle_rstar (bridgePair_sound n rstar rstar hn1 hrstar_ge5 hrstar_leγ hcheckC)

/-! ### Master Unconditional Theorem (for ALL $n \ge 1$) -/

/-- **Master Unconditional Cubic Bound for all $n \ge 159$:**
    Every sink-free synchronizing corank profile on $n \ge 159$ states satisfies
    $\operatorname{rt} \le \lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$. -/
theorem as24_theorem_1_2_sinkfree_ge_159 {n : ℕ} (P : SinkFreeCorankProfile n) (hn : 159 ≤ n) :
    P.totalReset ≤ as24ClosedPoly n := by
  apply nat_le_as24ClosedPoly_of_rat_le
  set m := (n - 1) / 2
  set γ := (125 * n) / 258
  set β₀ := (n + 8) / 9 + 1
  by_cases hall : ∀ j : ℕ, 1 ≤ j → j ≤ m → P.δ j ≤ 2 * m
  · have hlt := no_large_gap_bound P hn hall
    unfold as24ClosedRat
    have hnn : (0 : ℚ) ≤ (1 / 5 : ℚ) * (n : ℚ) ^ 2 := by positivity
    linarith
  · push Not at hall
    have hex : ∃ ρ : ℕ, 1 ≤ ρ ∧ ρ ≤ m ∧ 2 * m < P.δ ρ := hall
    classical
    let ρ := Nat.find hex
    have hρspec : 1 ≤ ρ ∧ ρ ≤ m ∧ 2 * m < P.δ ρ := Nat.find_spec hex
    have hδlt : ∀ j : ℕ, 1 ≤ j → j < ρ → P.δ j ≤ 2 * m := by
      intro j hj1 hjlt
      by_contra hgt
      exact Nat.find_min hex hjlt ⟨hj1, by omega, by omega⟩
    -- Notice `5 ≤ ρ` automatically because `2 * m ≥ 158 > 15 ≥ δ_1, δ_2, δ_3, δ_4`!
    have hρ5 : 5 ≤ ρ := by
      by_contra hlt5
      have hf := P.δ_frankl ρ (by omega)
      have hsmall15 : (ρ + 1) * (ρ + 2) / 2 ≤ 15 := by
        have : ρ = 1 ∨ ρ = 2 ∨ ρ = 3 ∨ ρ = 4 := by omega
        rcases this with h | h | h | h <;> rw [h] <;> norm_num
      omega
    by_cases hregA : γ < ρ
    · have ⟨hA1, hA2⟩ := regimeA_bound P hn ρ hregA hρspec.2.1 hδlt
      unfold as24ClosedRat
      have hnn : (0 : ℚ) ≤ (1 / 5 : ℚ) * (n : ℚ) ^ 2 := by positivity
      linarith
    · have hργ : ρ ≤ γ := by omega
      by_cases hfin : n ≤ 842
      · obtain ⟨hKfeas, hbr⟩ := finite_bridge_159_to_842 n ρ hn hfin hρ5 hργ
        have hKmax : γ * (m - γ + 1) ≤ max ρ β₀ * (max ρ β₀ + 1) :=
          le_trans hKfeas (Nat.mul_le_mul (le_max_right ρ β₀) (by omega))
        have h1 := corankProfile_le_dualUpperBound_early4 P (by omega) ρ (max ρ β₀) γ
          hρ5 (le_max_left ρ β₀) (by omega) (max_le hργ (by omega)) (by omega) (by omega)
          hKmax hρspec.2.2 hδlt
        exact le_trans h1 hbr
      · -- Analytic regimes B & C for all `n ≥ 843`
        have hn843 : 843 ≤ n := by omega
        have hKfeas : γ * (m - γ + 1) ≤ β₀ * (β₀ + 1) := by
          obtain ⟨_, _, ⟨_, hK1_hi⟩, ⟨_, hK0_le⟩, hKeq⟩ := K_exact_decomp n (by omega)
          have hnq : (843 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn843
          have hK_ub : ((γ * (m - γ + 1) : ℕ) : ℚ) ≤
              shitovH * (n : ℚ) ^ 2 + (367 / 516 : ℚ) * (n : ℚ) := by
            have h1 := mul_le_mul_of_nonneg_right hK1_hi (show (0 : ℚ) ≤ (n : ℚ) by linarith only [hnq])
            linarith only [hKeq, h1, hK0_le]
          have hβ_lo : (n : ℚ) / 9 ≤ (β₀ : ℚ) := by
            have h9 : n ≤ 9 * ((n + 8) / 9) := by omega
            have h9q : (n : ℚ) ≤ 9 * (((n + 8) / 9 : ℕ) : ℚ) := by exact_mod_cast h9
            have hβq : (((n + 8) / 9 : ℕ) : ℚ) + 1 = (β₀ : ℚ) := by push_cast [β₀]; rfl
            linarith only [h9q, hβq]
          have hq : ((γ * (m - γ + 1) : ℕ) : ℚ) ≤ ((β₀ * (β₀ + 1) : ℕ) : ℚ) := by
            push_cast at hK_ub ⊢
            unfold shitovH shitovG at hK_ub
            nlinarith only [hK_ub, hβ_lo, hnq]
          exact_mod_cast hq
        have hKmax : γ * (m - γ + 1) ≤ max ρ β₀ * (max ρ β₀ + 1) :=
          le_trans hKfeas (Nat.mul_le_mul (le_max_right ρ β₀) (by omega))
        have hdual := corankProfile_le_dualUpperBound P (by omega) ρ (max ρ β₀) γ
          hρspec.1 (le_max_left ρ β₀) (max_le hργ (by omega)) (by omega) (by omega)
          hKmax hρspec.2.2 hδlt
        by_cases hregB : ρ < β₀
        · have hmax : max ρ β₀ = β₀ := max_eq_right (by omega)
          rw [hmax] at hdual
          obtain ⟨hB1, hB2, _, _⟩ := regimeB_analytic_bound n ρ (by omega) hρspec.1 hregB
          linarith
        · have hmax : max ρ β₀ = ρ := max_eq_left (by omega)
          rw [hmax] at hdual
          obtain ⟨hC1, hC2⟩ := regimeC_analytic_bound n ρ hn843 (by omega) hργ
          linarith

/-- Sink-state coverage: Rystsov's $\frac{n(n - 1)}{2}$ is
    $\le \lfloor \frac{8257}{49923} n^3 + \frac{1}{5} n^2 \rfloor$ for every $n \ge 2$. -/
theorem rystsov_le_as24ClosedPoly (n : ℕ) (hn : 2 ≤ n) :
    n * (n - 1) / 2 ≤ as24ClosedPoly n := by
  by_cases hsmall : n ≤ 3
  · interval_cases n <;> decide
  · apply nat_le_as24ClosedPoly_of_rat_le
    have h1 : ((n * (n - 1) / 2 : ℕ) : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) / 2 := by
      have hle : (n * (n - 1) / 2) * 2 ≤ n * (n - 1) := Nat.div_mul_le_self _ _
      have hq : ((n * (n - 1) / 2 : ℕ) : ℚ) * 2 ≤ (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hle
      rw [Nat.cast_sub (by omega)] at hq
      push_cast at hq
      linarith
    unfold as24ClosedRat shitovConst
    have hnq : (4 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 4 ≤ n by omega)
    nlinarith

/-- **Complete Unconditional Summary (across ALL $n \ge 1$):**
    Combines small-$n$ Pin–Frankl ($1 \le n \le 158$), Rystsov's sink bound ($n \ge 2$),
    and the 3-regime sink-free proof ($n \ge 159$). -/
theorem as24_theorem_1_2_all_n :
    (∀ n : ℕ, 1 ≤ n → n ≤ 158 → pinFrankl n ≤ as24ClosedPoly n) ∧
    (∀ n : ℕ, 2 ≤ n → n * (n - 1) / 2 ≤ as24ClosedPoly n) ∧
    (∀ (n : ℕ) (P : SinkFreeCorankProfile n), 159 ≤ n → P.totalReset ≤ as24ClosedPoly n) ∧
    (∀ n : ℕ, 159 ≤ n → as24ClosedPoly n < pinFrankl n) :=
  ⟨as24_small_ge_pinFrankl, rystsov_le_as24ClosedPoly,
   fun _ P hn => as24_theorem_1_2_sinkfree_ge_159 P hn, as24_lt_pinFrankl_ge_159⟩

/-! ### Explicit Refutation of $+\frac{1}{6} n^2$ at $n = 1000, \gamma = 484, \rho = 200$ -/

/-- Shallow two-level chunked sum over `[0, N)` in blocks of `32` (keeps kernel `decide` depth `≤ 32`). -/
def sumRangeChunked (f : ℕ → ℕ) (N : ℕ) : ℕ :=
  ((List.range (N / 32)).foldl (fun acc b =>
      acc + (List.range 32).foldl (fun a j => a + f (b * 32 + j)) 0) 0) +
  (List.range (N % 32)).foldl (fun a j => a + f ((N / 32) * 32 + j)) 0

/-- Outward-rounded integer lower bound on $10^9 \cdot H(\beta, \gamma)$. -/
def harmonicScaledLo (β γ : ℕ) : ℕ :=
  sumRangeChunked (fun k => 1000000000 / (β + k + 1)) (γ - β)

/-- Outward-rounded integer upper bound on $10^9 \cdot H(\beta, \gamma)$. -/
def harmonicScaledHi (β γ : ℕ) : ℕ :=
  sumRangeChunked (fun k => (1000000000 + (β + k)) / (β + k + 1)) (γ - β)

private lemma foldl_add_eq_sum_range (f : ℕ → ℕ) (m : ℕ) :
    (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range m, f k := by
  have hgen : ∀ (l : List ℕ) (init : ℕ),
      l.foldl (fun acc k => acc + f k) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hgen, zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Finset.sum_range_succ]

private lemma sumRangeChunked_eq_sum (f : ℕ → ℕ) (N : ℕ) :
    sumRangeChunked f N = ∑ k ∈ Finset.range N, f k := by
  unfold sumRangeChunked
  rw [foldl_add_eq_sum_range, foldl_add_eq_sum_range]
  have hblocks : ∀ q : ℕ,
      ∑ b ∈ Finset.range q, (List.range 32).foldl (fun a j => a + f (b * 32 + j)) 0 =
        ∑ k ∈ Finset.range (q * 32), f k := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Finset.sum_range_succ, ih, foldl_add_eq_sum_range]
      rw [show (q + 1) * 32 = q * 32 + 32 by ring, Finset.sum_range_add]
  rw [hblocks (N / 32)]
  have hdiv : (N / 32) * 32 + N % 32 = N := by rw [mul_comm]; exact Nat.div_add_mod N 32
  conv_rhs => rw [← hdiv, Finset.sum_range_add]

lemma harmonicSum_sandwich (β γ : ℕ) (hβγ : β ≤ γ) :
    (harmonicScaledLo β γ : ℚ) / 1000000000 ≤ harmonicSum β γ ∧
    harmonicSum β γ ≤ (harmonicScaledHi β γ : ℚ) / 1000000000 := by
  unfold harmonicScaledLo harmonicScaledHi harmonicSum
  rw [sumRangeChunked_eq_sum, sumRangeChunked_eq_sum]
  have hshift : ∑ r ∈ Finset.Ico β γ, (1 : ℚ) / ((r : ℚ) + 1) =
      ∑ k ∈ Finset.range (γ - β), (1 : ℚ) / (((β + k : ℕ) : ℚ) + 1) := by
    refine Finset.sum_bij (fun r _ => r - β)
      (fun r hr => by rw [Finset.mem_Ico] at hr; exact Finset.mem_range.mpr (by omega))
      (fun r₁ h₁ r₂ h₂ h => by rw [Finset.mem_Ico] at h₁ h₂; omega)
      (fun k hk => by rw [Finset.mem_range] at hk; exact ⟨β + k, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun r hr => by rw [Finset.mem_Ico] at hr; congr 1; exact_mod_cast (show r + 1 = β + (r - β) + 1 by omega))
  rw [hshift, Nat.cast_sum, Nat.cast_sum, Finset.sum_div, Finset.sum_div]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have hdiv : (1000000000 / (β + k + 1)) * (β + k + 1) ≤ 1000000000 := Nat.div_mul_le_self _ _
    have hq : ((1000000000 / (β + k + 1) : ℕ) : ℚ) * (((β + k : ℕ) : ℚ) + 1) ≤ 1000000000 := by
      exact_mod_cast hdiv
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  · refine Finset.sum_le_sum fun k _ => ?_
    have hdiv : 1000000000 ≤ ((1000000000 + (β + k)) / (β + k + 1)) * (β + k + 1) := by
      have hrem := Nat.div_add_mod (1000000000 + (β + k)) (β + k + 1)
      rw [mul_comm] at hrem
      have hlt := Nat.mod_lt (1000000000 + (β + k)) (show 0 < β + k + 1 by omega)
      omega
    have hq : (1000000000 : ℚ) ≤
        (((1000000000 + (β + k)) / (β + k + 1) : ℕ) : ℚ) * (((β + k : ℕ) : ℚ) + 1) := by
      exact_mod_cast hdiv
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith

lemma harmonic_200_484_bounds :
    harmonicScaledLo 200 484 = 882302187 ∧ harmonicScaledHi 200 484 = 882302467 := by
  decide

/-- **Refutation of $+\frac{1}{6} n^2$ at $n = 1000$:**
    At $n = 1000, \gamma = \lfloor \frac{125 \cdot 1000}{258} \rfloor = 484, \rho = 200$,
    the exact un-capped telescoping dual achieves floor `165,566,213`, strictly exceeding
    $\lfloor \frac{8257}{49923} \cdot 1000^3 + \frac{1}{6} \cdot 1000^2 \rfloor = 165{,}561{,}374$. -/
theorem as24_refute_one_sixth_at_1000 :
    (125 * 1000) / 258 = 484 ∧
    ⌊dualUpperBound 1000 200 200 484⌋ = 165566213 ∧
    oneSixthPoly 1000 = 165561374 ∧
    (oneSixthPoly 1000 : ℤ) < ⌊dualUpperBound 1000 200 200 484⌋ := by
  have ⟨hlo_s, hhi_s⟩ := harmonicSum_sandwich 200 484 (by omega)
  have ⟨hlo_v, hhi_v⟩ := harmonic_200_484_bounds
  rw [hlo_v] at hlo_s
  rw [hhi_v] at hhi_s
  have hfl : ⌊dualUpperBound 1000 200 200 484⌋ = 165566213 := by
    rw [Int.floor_eq_iff]
    unfold dualUpperBound
    dsimp only
    norm_num at hlo_s hhi_s ⊢
    constructor <;> linarith
  have h16 : oneSixthPoly 1000 = 165561374 := by decide
  refine ⟨by norm_num, hfl, h16, ?_⟩
  omega

end CernyAutomata
