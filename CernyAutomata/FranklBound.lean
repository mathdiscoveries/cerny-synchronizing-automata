/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.SinkFreeDFABridge
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Kernel Proof of Frankl's (1982) Subset-Compression Bound and Unconditional DFA Bounds

Proves Frankl's (1982) subset-compression bound `frankl_subset_comp_bound` directly in pure-kernel
Lean 4 (`0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`
only), discharging `FranklSubsetCompBound` and yielding unconditional DFA-level universal cubic
reset-threshold bounds `as24_sinkfree_dfa_bound_ge_159_unconditional` (`n ≥ 159`, sink-free) and
`as24_dfa_bound_all_n_unconditional` (all synchronizing DFAs, `n ≥ 1`):

1. **Minimal-length compressing-word pullback:** For any synchronizing DFA `A` and `S` with
   `2 ≤ S.card`, a shortest compressing word `w` of length `L ≥ 1` merges two states `p₀, q₀ ∈ S`
   precisely at the last step. Setting `x_t = evalWord A p₀ (w.take (L - 1 - t))`,
   `y_t = evalWord A q₀ (w.take (L - 1 - t))`, and `A_t = univ \ imgSet A (w.take (L - 1 - t)) S`
   yields `L` pairs `(x_t, y_t)` and `d`-sets `A_t` (`d = |Q| - |S|`) satisfying `x_t ≠ y_t`,
   `x_t ∉ A_t`, `y_t ∉ A_t`, and `∀ u < t, x_u ∈ A_t ∨ y_u ∈ A_t`.
2. **Skew set-pair bound (`|B_t| = 2`, `|A_t| = d`) over `ℚ`:** Embedding `Q ↪ ℚ` via `e` and
   associating to each `(x, y)` the alternating monomial vector
   `wVec(r, s) = e(x)^r e(y)^s - e(x)^s e(y)^r` over the `(d + 1)(d + 2) / 2` pairs
   `0 ≤ r < s < d + 2`, the bilinear expansion of `(y - x) ∏_{a ∈ A_t} (x - e(a))(y - e(a))`
   yields linear functionals `φ_t` with `φ_t(w_t) ≠ 0` and `φ_t(w_u) = 0` for `u < t`.
   Triangular linear independence gives `L ≤ (d + 1)(d + 2) / 2`.
-/

section FranklProof

namespace CernyAutomata

/-- Coefficients of the monic polynomial `∏_{a ∈ rs} (X - a)` over `ℚ`. -/
private def rootsPoly : List ℚ → ℕ → ℚ
  | [], k => if k = 0 then 1 else 0
  | a :: rs, k =>
    (match k with | 0 => 0 | k' + 1 => rootsPoly rs k') - a * rootsPoly rs k

private def rootsPolyPrev (rs : List ℚ) : ℕ → ℚ
  | 0 => 0
  | k + 1 => rootsPoly rs k

private lemma rootsPoly_eq_zero_of_gt (rs : List ℚ) :
    ∀ k : ℕ, rs.length < k → rootsPoly rs k = 0 := by
  induction rs with
  | nil =>
    intro k hk
    have hne : k ≠ 0 := by simp at hk; omega
    simp [rootsPoly, hne]
  | cons a rs ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k' =>
      have hk1 : rs.length < k' := by simp at hk; omega
      have hk2 : rs.length < k' + 1 := by omega
      simp [rootsPoly, ih k' hk1, ih (k' + 1) hk2]

private lemma sum_rootsPoly_mul_pow (rs : List ℚ) :
    ∀ (m : ℕ), rs.length ≤ m → ∀ x : ℚ,
      (∑ k ∈ Finset.range (m + 1), rootsPoly rs k * x ^ k) =
        (rs.map (fun a => x - a)).prod := by
  induction rs with
  | nil =>
    intro m _ x
    rw [Finset.sum_eq_single 0]
    · simp [rootsPoly]
    · intro k _ hk0
      simp [rootsPoly, hk0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h0
  | cons a rs ih =>
    intro m hm x
    have hm1 : 1 ≤ m := by simp at hm; omega
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hlen : rs.length ≤ m' := by simp at hm; omega
    have hsplit :
        (∑ k ∈ Finset.range (m' + 1 + 1), rootsPoly (a :: rs) k * x ^ k) =
        (∑ k ∈ Finset.range (m' + 1 + 1), rootsPolyPrev rs k * x ^ k) -
          a * (∑ k ∈ Finset.range (m' + 1 + 1), rootsPoly rs k * x ^ k) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [rootsPoly, rootsPolyPrev]
      ring
    have hfirst :
        (∑ k ∈ Finset.range (m' + 1 + 1), rootsPolyPrev rs k * x ^ k) =
          x * (rs.map (fun b => x - b)).prod := by
      rw [Finset.sum_range_succ']
      simp only [rootsPolyPrev, zero_mul, add_zero]
      have hmul :
          (∑ k ∈ Finset.range (m' + 1), rootsPoly rs k * x ^ (k + 1)) =
            x * (∑ k ∈ Finset.range (m' + 1), rootsPoly rs k * x ^ k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ]
        ring
      rw [hmul, ih m' hlen x]
    have hsecond :
        (∑ k ∈ Finset.range (m' + 1 + 1), rootsPoly rs k * x ^ k) =
          (rs.map (fun b => x - b)).prod := by
      rw [Finset.sum_range_succ, rootsPoly_eq_zero_of_gt rs (m' + 1) (by omega), zero_mul,
        add_zero, ih m' hlen x]
    rw [hsplit, hfirst, hsecond]
    simp only [List.map_cons, List.prod_cons]
    ring

private lemma sum_rootsPolyPrev_mul_pow (rs : List ℚ) (d : ℕ) (hd : rs.length ≤ d) (x : ℚ) :
    (∑ k ∈ Finset.range (d + 2), rootsPolyPrev rs k * x ^ k) =
      x * (rs.map (fun a => x - a)).prod := by
  rw [Finset.sum_range_succ']
  simp only [rootsPolyPrev, zero_mul, add_zero]
  have hmul :
      (∑ k ∈ Finset.range (d + 1), rootsPoly rs k * x ^ (k + 1)) =
        x * (∑ k ∈ Finset.range (d + 1), rootsPoly rs k * x ^ k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]
    ring
  rw [hmul, sum_rootsPoly_mul_pow rs d hd x]

/-- Upper-triangular index set `{ (r, s) ∈ Fin (d + 2)² | r < s }`. -/
private def pairIdx (d : ℕ) : Finset (Fin (d + 2) × Fin (d + 2)) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private lemma card_pairIdx (d : ℕ) :
    (pairIdx d).card = (d + 1) * (d + 2) / 2 := by
  let m := d + 2
  let ltS : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 < p.2)
  let gtS : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.2 < p.1)
  let eqS : Finset (Fin m × Fin m) := Finset.univ.filter (fun p => p.1 = p.2)
  have hlt_gt : ltS.card = gtS.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [ltS, gtS, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [ltS, gtS, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have heq_card : eqS.card = m := by
    have hbij : eqS.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [eqS, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
      · intro i _
        refine ⟨(i, i), ?_, rfl⟩
        simp [eqS]
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hd_lt_gt : Disjoint ltS gtS := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltS, gtS, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hd_ltgt_eq : Disjoint (ltS ∪ gtS) eqS := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltS, gtS, eqS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by first | exact hp2 | exact hp2.symm)
  have hunion : (ltS ∪ gtS) ∪ eqS = Finset.univ := by
    ext p
    simp only [ltS, gtS, eqS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : ltS.card + gtS.card + eqS.card = m * m := by
    have hc1 := Finset.card_union_of_disjoint hd_ltgt_eq
    have hc2 := Finset.card_union_of_disjoint hd_lt_gt
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc1
    omega
  change ltS.card = (d + 1) * (d + 2) / 2
  have hm2 : m * m = (d + 1) * (d + 2) + m := by
    dsimp [m]
    ring
  omega

/-- Alternating monomial vector `(r, s) ↦ x^r y^s - x^s y^r` indexed by `pairIdx d`. -/
private def altVec (d : ℕ) (x y : ℚ) : pairIdx d → ℚ :=
  fun p => x ^ p.1.1.val * y ^ p.1.2.val - x ^ p.1.2.val * y ^ p.1.1.val

/-- Alternating polynomial-coefficient bilinear kernel for a root list `rs` of length `≤ d`. -/
private def betaCoeff (rs : List ℚ) (r s : ℕ) : ℚ :=
  rootsPoly rs r * rootsPolyPrev rs s - rootsPolyPrev rs r * rootsPoly rs s

private lemma betaCoeff_skew (rs : List ℚ) (r s : ℕ) :
    betaCoeff rs s r = -betaCoeff rs r s := by
  unfold betaCoeff
  ring

private lemma betaCoeff_diag (rs : List ℚ) (r : ℕ) :
    betaCoeff rs r r = 0 := by
  unfold betaCoeff
  ring

/-- Core algebraic identity: pairing `altVec d x y` against `betaCoeff rs` reproduces
`(y - x) · ∏_{a ∈ rs} (x - a) · ∏_{a ∈ rs} (y - a)`. -/
private lemma sum_betaCoeff_mul_altVec (rs : List ℚ) (d : ℕ) (hd : rs.length ≤ d) (x y : ℚ) :
    (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * altVec d x y p) =
      (y - x) * (rs.map (fun a => x - a)).prod * (rs.map (fun a => y - a)).prod := by
  have hPx : (∑ r : Fin (d + 2), rootsPoly rs r.val * x ^ r.val) =
      (rs.map (fun a => x - a)).prod := by
    rw [Fin.sum_univ_eq_sum_range (fun k => rootsPoly rs k * x ^ k) (d + 2)]
    exact sum_rootsPoly_mul_pow rs (d + 1) (by omega) x
  have hPy : (∑ s : Fin (d + 2), rootsPoly rs s.val * y ^ s.val) =
      (rs.map (fun a => y - a)).prod := by
    rw [Fin.sum_univ_eq_sum_range (fun k => rootsPoly rs k * y ^ k) (d + 2)]
    exact sum_rootsPoly_mul_pow rs (d + 1) (by omega) y
  have hxPx : (∑ r : Fin (d + 2), rootsPolyPrev rs r.val * x ^ r.val) =
      x * (rs.map (fun a => x - a)).prod := by
    rw [Fin.sum_univ_eq_sum_range (fun k => rootsPolyPrev rs k * x ^ k) (d + 2)]
    exact sum_rootsPolyPrev_mul_pow rs d hd x
  have hyPy : (∑ s : Fin (d + 2), rootsPolyPrev rs s.val * y ^ s.val) =
      y * (rs.map (fun a => y - a)).prod := by
    rw [Fin.sum_univ_eq_sum_range (fun k => rootsPolyPrev rs k * y ^ k) (d + 2)]
    exact sum_rootsPolyPrev_mul_pow rs d hd y
  have hrhs_expand :
      (y - x) * (rs.map (fun a => x - a)).prod * (rs.map (fun a => y - a)).prod =
        ∑ p : Fin (d + 2) × Fin (d + 2),
          betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val) := by
    have hring :
        (y - x) * (rs.map (fun a => x - a)).prod * (rs.map (fun a => y - a)).prod =
          (rs.map (fun a => x - a)).prod * (y * (rs.map (fun a => y - a)).prod) -
            (x * (rs.map (fun a => x - a)).prod) * (rs.map (fun a => y - a)).prod := by
      ring
    rw [hring, ← hxPx, ← hyPy, ← hPx, ← hPy, Finset.sum_mul_sum, Finset.sum_mul_sum,
      ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold betaCoeff
    ring
  rw [hrhs_expand]
  let ltS : Finset (Fin (d + 2) × Fin (d + 2)) := pairIdx d
  let gtS : Finset (Fin (d + 2) × Fin (d + 2)) := Finset.univ.filter (fun p => p.2 < p.1)
  let eqS : Finset (Fin (d + 2) × Fin (d + 2)) := Finset.univ.filter (fun p => p.1 = p.2)
  have hd_lt_gt : Disjoint ltS gtS := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltS, gtS, pairIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hd_ltgt_eq : Disjoint (ltS ∪ gtS) eqS := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [ltS, gtS, eqS, pairIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp1 hp2
    rcases hp1 with h | h <;> exact ne_of_lt h (by first | exact hp2 | exact hp2.symm)
  have hunion : (ltS ∪ gtS) ∪ eqS = Finset.univ := by
    ext p
    simp only [ltS, gtS, eqS, pairIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hsum_split :
      (∑ p : Fin (d + 2) × Fin (d + 2),
        betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) =
      (∑ p ∈ ltS, betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) +
      (∑ p ∈ gtS, betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) +
      (∑ p ∈ eqS, betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) := by
    rw [← hunion, Finset.sum_union hd_ltgt_eq, Finset.sum_union hd_lt_gt]
  have heq_zero :
      (∑ p ∈ eqS, betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [eqS, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp, betaCoeff_diag, zero_mul]
  have hgt_swap :
      (∑ p ∈ gtS, betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val)) =
      ∑ p ∈ ltS, -(betaCoeff rs p.1.val p.2.val * (x ^ p.2.val * y ^ p.1.val)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [gtS, ltS, pairIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [gtS, ltS, pairIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
    · intro p _
      simp only [betaCoeff_skew rs p.2.val p.1.val]
      ring
  rw [hsum_split, heq_zero, add_zero, hgt_swap, ← Finset.sum_add_distrib]
  have hcoe :
      (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * altVec d x y p) =
      ∑ p ∈ ltS,
        betaCoeff rs p.1.val p.2.val * (x ^ p.1.val * y ^ p.2.val - x ^ p.2.val * y ^ p.1.val) := by
    simpa [ltS, altVec] using
      (Finset.sum_coe_sort (pairIdx d)
        (fun p => betaCoeff rs p.1.val p.2.val *
          (x ^ p.1.val * y ^ p.2.val - x ^ p.2.val * y ^ p.1.val)))
  rw [hcoe]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

/-- Skew set-pair theorem (`|B_t| = 2`, `|A_t| = d`) over an arbitrary finite ground set `Q`. -/
private lemma skew_bollobas_pair {Q : Type*} [Fintype Q] [DecidableEq Q]
    (L d : ℕ) (x y : Fin L → Q) (A : Fin L → Finset Q)
    (hcard : ∀ t : Fin L, (A t).card ≤ d)
    (hne : ∀ t : Fin L, x t ≠ y t)
    (hdisj : ∀ t : Fin L, x t ∉ A t ∧ y t ∉ A t)
    (hskew : ∀ u t : Fin L, u < t → x u ∈ A t ∨ y u ∈ A t) :
    L ≤ (d + 1) * (d + 2) / 2 := by
  let e : Q → ℚ := fun q => ((Fintype.equivFin Q q).val : ℚ)
  have he_inj : Function.Injective e := by
    intro q₁ q₂ h
    have hv : (Fintype.equivFin Q q₁).val = (Fintype.equivFin Q q₂).val :=
      Nat.cast_injective h
    exact (Fintype.equivFin Q).injective (Fin.ext hv)
  let W : Fin L → (pairIdx d → ℚ) := fun u => altVec d (e (x u)) (e (y u))
  let M : (Fin L → ℚ) →ₗ[ℚ] (pairIdx d → ℚ) :=
    { toFun := fun g p => ∑ u : Fin L, g u * W u p
      map_add' := fun g₁ g₂ => by
        ext p
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        ext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  have hM_inj : Function.Injective M := by
    intro g₁ g₂ heq
    have hzero : ∀ g : Fin L → ℚ, M g = 0 → ∀ u : Fin L, g u = 0 := by
      intro g hMg
      by_contra hnot
      push Not at hnot
      let T : Finset (Fin L) := Finset.univ.filter (fun u => g u ≠ 0)
      have hTne : T.Nonempty := by
        obtain ⟨u, hu⟩ := hnot
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
      let t : Fin L := T.max' hTne
      have hgt : g t ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
      have hgt_zero : ∀ u : Fin L, t < u → g u = 0 := by
        intro u htu
        by_contra hgu
        have huT : u ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hgu⟩
        exact not_le_of_gt htu (Finset.le_max' T u huT)
      let rs : List ℚ := (A t).toList.map e
      have hrs_len : rs.length ≤ d := by
        simpa [rs] using hcard t
      have hpair_sum :
          (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * M g p) = 0 := by
        rw [hMg]
        simp
      have hcomm :
          (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * M g p) =
            ∑ u : Fin L,
              g u * (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W u p) := by
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      have hprod_eval : ∀ u : Fin L,
          (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W u p) =
            (e (y u) - e (x u)) *
              (rs.map (fun a => e (x u) - a)).prod *
              (rs.map (fun a => e (y u) - a)).prod := fun u =>
        sum_betaCoeff_mul_altVec rs d hrs_len (e (x u)) (e (y u))
      have hprod_zero_of_mem : ∀ z : Q, z ∈ A t →
          (rs.map (fun a => e z - a)).prod = 0 := by
        intro z hz
        rw [List.prod_eq_zero_iff]
        refine List.mem_map.mpr ⟨e z, ?_, sub_self (e z)⟩
        exact List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩
      have hprod_ne_zero_of_not_mem : ∀ z : Q, z ∉ A t →
          (rs.map (fun a => e z - a)).prod ≠ 0 := by
        intro z hz h0
        rw [List.prod_eq_zero_iff] at h0
        obtain ⟨c, hc, hcz⟩ := List.mem_map.mp h0
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        have hza : z = a := he_inj (sub_eq_zero.mp hcz)
        exact hz (hza ▸ Finset.mem_toList.mp ha)
      have hsingle :
          (∑ u : Fin L, g u * (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W u p)) =
            g t * (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W t p) := by
        refine Finset.sum_eq_single t ?_ ?_
        · intro u _ hut
          rcases lt_or_gt_of_ne hut with hlt | hgt'
          · rw [hprod_eval u]
            rcases hskew u t hlt with hxA | hyA
            · rw [hprod_zero_of_mem (x u) hxA, mul_zero, zero_mul, mul_zero]
            · rw [hprod_zero_of_mem (y u) hyA, mul_zero, mul_zero]
          · rw [hgt_zero u hgt', zero_mul]
        · intro ht
          exact absurd (Finset.mem_univ t) ht
      have hdiag_ne :
          (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W t p) ≠ 0 := by
        rw [hprod_eval t]
        have hxy : e (y t) - e (x t) ≠ 0 :=
          sub_ne_zero.mpr (fun h => hne t (he_inj h.symm))
        have hxA := hprod_ne_zero_of_not_mem (x t) (hdisj t).1
        have hyA := hprod_ne_zero_of_not_mem (y t) (hdisj t).2
        exact mul_ne_zero (mul_ne_zero hxy hxA) hyA
      have hprod0 : g t * (∑ p : pairIdx d, betaCoeff rs p.1.1.val p.1.2.val * W t p) = 0 := by
        rw [← hsingle, ← hcomm, hpair_sum]
      exact mul_ne_zero hgt hdiag_ne hprod0
    have hsub : M (g₁ - g₂) = 0 := by
      rw [LinearMap.map_sub, heq, sub_self]
    ext u
    exact sub_eq_zero.mp (hzero (g₁ - g₂) hsub u)
  have hfr : Module.finrank ℚ (Fin L → ℚ) ≤ Module.finrank ℚ (pairIdx d → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hM_inj
  have hL : Module.finrank ℚ (Fin L → ℚ) = L := by simp
  have hR : Module.finrank ℚ (pairIdx d → ℚ) = (pairIdx d).card := by simp
  rw [hL, hR, card_pairIdx] at hfr
  exact hfr

private lemma frankl_subset_comp_bound_aux {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    FranklSubsetCompBound A := by
  classical
  intro S hS2
  have hex : ∃ m : ℕ, ∃ w : List α, w.length = m ∧ IsCompWord A S w := by
    obtain ⟨ws, hws⟩ := hsync
    refine ⟨ws.length, ws, rfl, ?_⟩
    unfold IsCompWord
    have hle : (imgSet A ws S).card ≤ (imgSet A ws Finset.univ).card :=
      Finset.card_le_card (imgSet_mono A ws (Finset.subset_univ S))
    unfold IsSyncWord at hws
    omega
  let L : ℕ := Nat.find hex
  obtain ⟨w, hwlen, hwcomp⟩ := Nat.find_spec hex
  have hmin : ∀ u : List α, IsCompWord A S u → L ≤ u.length := fun u hu =>
    Nat.find_min' hex ⟨u, rfl, hu⟩
  have hL_pos : 1 ≤ L := by
    by_contra h0
    have hL0 : L = 0 := by omega
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (hwlen.trans hL0)
    rw [hwnil] at hwcomp
    unfold IsCompWord at hwcomp
    simp [imgSet_nil] at hwcomp
  have hcard_take : ∀ i : ℕ, i < L → (imgSet A (w.take i) S).card = S.card := by
    intro i hi
    have hle := card_imgSet_le A (w.take i) S
    have hnot : ¬ IsCompWord A S (w.take i) := by
      intro hcomp
      have hge := hmin (w.take i) hcomp
      have hlen_i : (w.take i).length = i := by
        rw [List.length_take, hwlen]
        exact Nat.min_eq_left (le_of_lt hi)
      omega
    unfold IsCompWord at hnot
    omega
  -- Split `w = w.take (L - 1) ++ w.drop (L - 1)` to extract a colliding pair at step `L - 1`
  have hw_split : w.take (L - 1) ++ w.drop (L - 1) = w := List.take_append_drop (L - 1) w
  have hcomp_last : IsCompWord A (imgSet A (w.take (L - 1)) S) (w.drop (L - 1)) := by
    unfold IsCompWord
    rw [← imgSet_append, hw_split, hcard_take (L - 1) (by omega)]
    exact hwcomp
  obtain ⟨p, hp, q, hq, hpq_ne, hpq_eq⟩ :=
    (isCompWord_iff_exists_pair A (imgSet A (w.take (L - 1)) S) (w.drop (L - 1))).mp hcomp_last
  obtain ⟨p₀, hp₀S, hp₀_eq⟩ := mem_imgSet.mp hp
  obtain ⟨q₀, hq₀S, hq₀_eq⟩ := mem_imgSet.mp hq
  have hpq_full : evalWord A p₀ w = evalWord A q₀ w := by
    rw [← hw_split, evalWord_append, evalWord_append, hp₀_eq, hq₀_eq, hpq_eq]
  -- Define the `L` pairs `(x t, y t)` and complements `At t` along `w`
  let x : Fin L → Q := fun t => evalWord A p₀ (w.take (L - 1 - t.val))
  let y : Fin L → Q := fun t => evalWord A q₀ (w.take (L - 1 - t.val))
  let At : Fin L → Finset Q := fun t => Finset.univ \ imgSet A (w.take (L - 1 - t.val)) S
  let d : ℕ := Fintype.card Q - S.card
  have hcard_At : ∀ t : Fin L, (At t).card ≤ d := by
    intro t
    have hc : (Finset.univ \ imgSet A (w.take (L - 1 - t.val)) S).card =
        Fintype.card Q - S.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        hcard_take (L - 1 - t.val) (by omega)]
    exact le_of_eq hc
  have hne_xy : ∀ t : Fin L, x t ≠ y t := by
    intro t heq
    have htake_eq :
        w.take (L - 1 - t.val) ++ (w.take (L - 1)).drop (L - 1 - t.val) = w.take (L - 1) := by
      have h1 : (w.take (L - 1)).take (L - 1 - t.val) = w.take (L - 1 - t.val) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [← h1]
      exact List.take_append_drop (L - 1 - t.val) (w.take (L - 1))
    have hpq : p = q := by
      rw [← hp₀_eq, ← hq₀_eq, ← htake_eq, evalWord_append, evalWord_append]
      exact congrArg (fun z => evalWord A z ((w.take (L - 1)).drop (L - 1 - t.val))) heq
    exact hpq_ne hpq
  have hdisj_At : ∀ t : Fin L, x t ∉ At t ∧ y t ∉ At t := by
    intro t
    constructor
    · simp only [At, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact mem_imgSet.mpr ⟨p₀, hp₀S, rfl⟩
    · simp only [At, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact mem_imgSet.mpr ⟨q₀, hq₀S, rfl⟩
  have hskew_At : ∀ u t : Fin L, u < t → x u ∈ At t ∨ y u ∈ At t := by
    intro u t hut
    by_contra hboth
    push Not at hboth
    have hxu : x u ∈ imgSet A (w.take (L - 1 - t.val)) S := by
      simpa [At] using hboth.1
    have hyu : y u ∈ imgSet A (w.take (L - 1 - t.val)) S := by
      simpa [At] using hboth.2
    let suf : List α := w.drop (L - 1 - u.val)
    have hxu_eq : evalWord A (x u) suf = evalWord A p₀ w := by
      dsimp [x, suf]
      rw [← evalWord_append, List.take_append_drop]
    have hyu_eq : evalWord A (y u) suf = evalWord A q₀ w := by
      dsimp [y, suf]
      rw [← evalWord_append, List.take_append_drop]
    have hcomp_suf : IsCompWord A (imgSet A (w.take (L - 1 - t.val)) S) suf :=
      (isCompWord_iff_exists_pair A _ suf).mpr
        ⟨x u, hxu, y u, hyu, hne_xy u, hxu_eq.trans (hpq_full.trans hyu_eq.symm)⟩
    have hcomp_short : IsCompWord A S (w.take (L - 1 - t.val) ++ suf) := by
      unfold IsCompWord at hcomp_suf ⊢
      rw [imgSet_append]
      rw [hcard_take (L - 1 - t.val) (by omega)] at hcomp_suf
      exact hcomp_suf
    have hge := hmin (w.take (L - 1 - t.val) ++ suf) hcomp_short
    have hlen_short : (w.take (L - 1 - t.val) ++ suf).length < L := by
      rw [List.length_append, List.length_take, List.length_drop, hwlen,
        Nat.min_eq_left (by omega)]
      have hut' : u.val < t.val := hut
      omega
    omega
  have hL_le : L ≤ (d + 1) * (d + 2) / 2 :=
    skew_bollobas_pair L d x y At hcard_At hne_xy hdisj_At hskew_At
  exact ⟨w, hwlen.symm ▸ hL_le, hwcomp⟩

end CernyAutomata

end FranklProof

@[expose] public section

namespace CernyAutomata

/-- **Frankl's (1982) Subset-Compression Bound (Unconditional Pure-Kernel Proof):**
    Every synchronizing finite DFA `A` satisfies `FranklSubsetCompBound A`: every subset
    `S : Finset Q` with `2 ≤ S.card` admits a compressing word `w` of length at most
    `(|Q| - |S| + 1)(|Q| - |S| + 2) / 2`. -/
theorem frankl_subset_comp_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    FranklSubsetCompBound A :=
  frankl_subset_comp_bound_aux A hsync

/-- **Unconditional DFA-Level Sink-Free Explicit Cubic Bound (`n ≥ 159`):**
    For every synchronizing sink-free finite DFA `A` with `159 ≤ Fintype.card Q`,
    proves unconditionally in pure-kernel Lean 4 that
    `rt(A) ≤ floor((8257/49923) n^3 + (1/5) n^2)`. -/
theorem as24_sinkfree_dfa_bound_ge_159_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 159 ≤ Fintype.card Q)
    (hsync : IsSynchronizing A) (hsf : IsSinkFree A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) :=
  as24_sinkfree_dfa_bound_ge_159 A hn hsync hsf (frankl_subset_comp_bound A hsync)

/-- **Unconditional Unified DFA-Level Explicit Cubic Bound (All `n ≥ 1`):**
    For every synchronizing finite DFA `A` with `1 ≤ Fintype.card Q`, proves unconditionally
    in pure-kernel Lean 4 (zero external hypotheses) that
    `rt(A) ≤ floor((8257/49923) n^3 + (1/5) n^2)`. -/
theorem as24_dfa_bound_all_n_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) :=
  as24_dfa_bound_all_n A hn hsync (frankl_subset_comp_bound A hsync)

end CernyAutomata
