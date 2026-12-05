/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic

import Mathlib.Tactic
import CernyAutomata.SmallProfilesCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Kernel Profiles for Eight Named Sporadic Extremal Examples

Thin semantic bridge connecting the zero-Mathlib `decide +kernel` certificates in
`CernyAutomata.SmallProfilesCore` directly to `DFA (Fin n) α` (`HasExactResetThreshold`,
`HasExactRankThreshold`, `HasExactCompThreshold`, `HasExactExtThreshold`, and
`HasExactAvoidingThreshold`), computing and certifying exact profiles on eight named
non-Černý sporadic extremal transition tables (without establishing catalog completeness
for `n = 3..6`):

- **`b3_full_profile`** (`B_3`, `n = 3`, `|Σ| = 2`): `rt = 4`, corank `(0, 1, 4)`,
  `c_max = (3, 1)`, `e_max = (2, 3)`, `at = (3, 2, 1)`.
- **`t31_full_profile`** (`T_{3,1}`, `n = 3`, `|Σ| = 3`): `rt = 4`, corank `(0, 1, 4)`,
  `c_max = (3, 1)`, `e_max = (2, 3)`, `at = (2, 1, 3)`.
- **`t32_full_profile`** (`T_{3,2}`, `n = 3`, `|Σ| = 3`): `rt = 4`, corank `(0, 1, 4)`,
  `c_max = (3, 1)`, `e_max = (3, 3)`, `at = (3, 2, 1)`.
- **`cpr4_full_profile`** (`CPR_4`, `n = 4`, `|Σ| = 2`): `rt = 9`, corank `(0, 1, 4, 9)`,
  `c_max = (6, 3, 1)`, `e_max = (4, 4, 6)`, `at = (6, 2, 3, 1)`.
- **`t41_full_profile`** (`T_{4,1}`, `n = 4`, `|Σ| = 3`): `rt = 9`, corank `(0, 1, 4, 9)`,
  `c_max = (6, 3, 1)`, `e_max = (3, 4, 6)`, `at = (3, 6, 2, 1)`.
- **`t42_full_profile`** (`T_{4,2}`, `n = 4`, `|Σ| = 3`): `rt = 9`, corank `(0, 1, 4, 9)`,
  `c_max = (6, 3, 1)`, `e_max = (3, 4, 4)`, `at = (4, 1, 3, 2)`.
- **`roman5_full_profile`** (`R_5`, `n = 5`, `|Σ| = 3`): `rt = 16`, corank `(0, 1, 4, 9, 16)`,
  `c_max = (9, 6, 3, 1)`, `e_max = (3, 4, 7, 7)`, `at = (2, 1, 6, 3, 7)`.
- **`kari6_comp_ext_avoid_profile`** (`K_6`, `n = 6`, `|Σ| = 2`): `c_max = (11, 8, 6, 3, 1)`,
  `e_max = (4, 4, 7, 8, 8)`, `at = (7, 8, 6, 3, 1, 2)` (complementing `kari6_corank_profile`
  and `kari6_exact_rt` in `KariCorank.lean`).
-/

section SmallProfilesBridge

namespace CernyAutomata

open SmallProfilesCore

/-! ### Generic Arithmetic Bitmask & Quantifier Soundness -/

private lemma allBelow_sound (bound : ℕ) (p : ℕ → Bool)
    (h : allBelow bound p = true) : ∀ i : ℕ, i < bound → p i = true := by
  induction bound with
  | zero => intro i hi; omega
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi
    by_cases hik : i = k
    · subst hik; exact h.2
    · exact ih h.1 i (by omega)

private lemma anyBelow_sound (bound : ℕ) (p : ℕ → Bool)
    (h : anyBelow bound p = true) : ∃ i : ℕ, i < bound ∧ p i = true := by
  induction bound with
  | zero => simp [anyBelow] at h
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · obtain ⟨i, hi, hpi⟩ := ih h1
      exact ⟨i, by omega, hpi⟩
    · exact ⟨k, Nat.lt_succ_self k, h2⟩

private lemma anyBelow_of_exists (bound : ℕ) (p : ℕ → Bool)
    {i : ℕ} (hi : i < bound) (hpi : p i = true) : anyBelow bound p = true := by
  induction bound with
  | zero => omega
  | succ k ih =>
    simp only [anyBelow, Bool.or_eq_true]
    by_cases hik : i = k
    · subst hik; exact Or.inr hpi
    · exact Or.inl (ih (by omega))

private lemma nat_div_eq_of_mul_add {a d q r : ℕ} (hr : r < d) (h : d * q + r = a) :
    a / d = q := by
  rw [← h, Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hr, add_zero]

private lemma maskOfPred_lt (p : ℕ → Bool) (k : ℕ) : maskOfPred p k < 2 ^ k := by
  induction k with
  | zero => simp [maskOfPred]
  | succ k ih =>
    simp only [maskOfPred, pow_succ]
    split_ifs <;> omega

private lemma bitAt_add_two_pow {r k j : ℕ} (hr : r < 2 ^ k) :
    bitAt (r + 2 ^ k) j = if j = k then true else bitAt r j := by
  by_cases hjk : j = k
  · subst hjk
    have hdiv : (r + 2 ^ j) / 2 ^ j = 1 := nat_div_eq_of_mul_add hr (by ring)
    simp [bitAt, hdiv]
  · simp only [hjk, ↓reduceIte]
    by_cases hlt : j < k
    · have hk_eq : k = j + 1 + (k - j - 1) := by omega
      have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
        conv_lhs => rw [hk_eq, pow_add, pow_add, pow_one]
        ring
      have hjpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
      have hdiv_r : 2 ^ j * (r / 2 ^ j) + r % 2 ^ j = r := Nat.div_add_mod r (2 ^ j)
      have hmod_r : r % 2 ^ j < 2 ^ j := Nat.mod_lt r hjpos
      have hdiv : (r + 2 ^ k) / 2 ^ j = r / 2 ^ j + 2 * 2 ^ (k - j - 1) :=
        nat_div_eq_of_mul_add hmod_r (by linarith)
      unfold bitAt
      rw [hdiv]
      have hmod_eq : (r / 2 ^ j + 2 * 2 ^ (k - j - 1)) % 2 = (r / 2 ^ j) % 2 := by omega
      rw [hmod_eq]
    · have hpow : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have hsum_lt : r + 2 ^ k < 2 ^ j := by
        have h2k : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
        omega
      have hdiv1 : (r + 2 ^ k) / 2 ^ j = 0 := Nat.div_eq_of_lt hsum_lt
      have hdiv2 : r / 2 ^ j = 0 := Nat.div_eq_of_lt (by omega)
      simp [bitAt, hdiv1, hdiv2]

private lemma bitAt_maskOfPred (p : ℕ → Bool) (k j : ℕ) :
    bitAt (maskOfPred p k) j = (decide (j < k) && p j) := by
  induction k with
  | zero => simp [maskOfPred, bitAt]
  | succ k ih =>
    simp only [maskOfPred]
    cases hpk : p k with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hjk : j = k
      · subst hjk
        simp [hpk]
      · have hdec : decide (j < k) = decide (j < k + 1) := by
          by_cases hlt : j < k
          · simp [hlt, show j < k + 1 by omega]
          · simp [hlt, show ¬ j < k + 1 by omega]
        rw [hdec]
    | true =>
      simp only [↓reduceIte]
      rw [bitAt_add_two_pow (maskOfPred_lt p k), ih]
      by_cases hjk : j = k
      · subst hjk
        simp [hpk]
      · simp only [hjk, ↓reduceIte]
        have hdec : decide (j < k) = decide (j < k + 1) := by
          by_cases hlt : j < k
          · simp [hlt, show j < k + 1 by omega]
          · simp [hlt, show ¬ j < k + 1 by omega]
        rw [hdec]

private lemma maskOfPred_true (n : ℕ) : maskOfPred (fun _ => true) n = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [maskOfPred, ↓reduceIte, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega

private lemma bitAt_full (n j : ℕ) : bitAt (2 ^ n - 1) j = decide (j < n) := by
  rw [← maskOfPred_true n, bitAt_maskOfPred, Bool.and_true]

private lemma bitAt_two_pow (t j : ℕ) : bitAt (2 ^ t) j = decide (j = t) := by
  have h := bitAt_add_two_pow (r := 0) (k := t) (j := j) (Nat.pow_pos (by omega))
  rw [zero_add] at h
  rw [h]
  by_cases hjt : j = t
  · simp [hjt]
  · simp [hjt, bitAt]

private lemma bitAt_div_two (m j : ℕ) : bitAt (m / 2) j = bitAt m (j + 1) := by
  have h2 : 2 * (m / 2) + m % 2 = m := Nat.div_add_mod m 2
  have hm2 : m % 2 < 2 := Nat.mod_lt m (by omega)
  have hp : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hj : 2 ^ j * ((m / 2) / 2 ^ j) + (m / 2) % 2 ^ j = m / 2 := Nat.div_add_mod (m / 2) (2 ^ j)
  have hmj : (m / 2) % 2 ^ j < 2 ^ j := Nat.mod_lt (m / 2) hp
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
  have hrem : 2 * ((m / 2) % 2 ^ j) + m % 2 < 2 ^ (j + 1) := by omega
  have hmul : 2 ^ (j + 1) * ((m / 2) / 2 ^ j) + (2 * ((m / 2) % 2 ^ j) + m % 2) = m := by
    rw [hpow]; linarith
  have hdiv : m / 2 ^ (j + 1) = (m / 2) / 2 ^ j := nat_div_eq_of_mul_add hrem hmul
  unfold bitAt
  rw [hdiv]

private lemma eq_of_bitAt_eq :
    ∀ (k m₁ m₂ : ℕ), m₁ < 2 ^ k → m₂ < 2 ^ k →
      (∀ j : ℕ, j < k → bitAt m₁ j = bitAt m₂ j) → m₁ = m₂
  | 0, _, _, hm₁, hm₂, _ => by omega
  | k + 1, m₁, m₂, hm₁, hm₂, h => by
    have hmod : m₁ % 2 = m₂ % 2 := by
      have h0 := h 0 (by omega)
      unfold bitAt at h0
      simp only [pow_zero, Nat.div_one] at h0
      have hm1 : m₁ % 2 = 0 ∨ m₁ % 2 = 1 := by omega
      have hm2 : m₂ % 2 = 0 ∨ m₂ % 2 = 1 := by omega
      rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> simp [h1, h2] at h0 ⊢
    have hdiv : m₁ / 2 = m₂ / 2 := by
      refine eq_of_bitAt_eq k (m₁ / 2) (m₂ / 2) ?_ ?_ ?_
      · rw [pow_succ] at hm₁; omega
      · rw [pow_succ] at hm₂; omega
      · intro j hj
        rw [bitAt_div_two, bitAt_div_two]
        exact h (j + 1) (by omega)
    omega

private def bitMaskToFinset (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => bitAt m i.val = true)

private lemma mem_bitMaskToFinset {n m : ℕ} {q : Fin n} :
    q ∈ bitMaskToFinset n m ↔ bitAt m q.val = true := by
  simp [bitMaskToFinset]

private lemma bitMaskToFinset_full (n : ℕ) : bitMaskToFinset n (2 ^ n - 1) = Finset.univ := by
  ext q
  simp [mem_bitMaskToFinset, bitAt_full, q.isLt]

private lemma bitMaskToFinset_two_pow {n : ℕ} (q : Fin n) :
    bitMaskToFinset n (2 ^ q.val) = {q} := by
  ext x
  simp only [mem_bitMaskToFinset, bitAt_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩

private lemma popcount_eq_sum_range (n m : ℕ) :
    popcount n m = ∑ i ∈ Finset.range n, if bitAt m i then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp [popcount]
  | succ n ih => simp only [popcount, Finset.sum_range_succ, ih]

private lemma popcount_eq_card_bitMaskToFinset (n m : ℕ) :
    popcount n m = (bitMaskToFinset n m).card := by
  rw [popcount_eq_sum_range]
  have h1 : (∑ i : Fin n, if bitAt m i.val then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.range n, if bitAt m i then (1 : ℕ) else 0 :=
    Fin.sum_univ_eq_sum_range (fun i => if bitAt m i then (1 : ℕ) else 0) n
  rw [← h1]
  unfold bitMaskToFinset
  simp [Finset.sum_boole]

private def finsetToBitMask {n : ℕ} (S : Finset (Fin n)) : ℕ :=
  maskOfPred (fun j => if h : j < n then decide (⟨j, h⟩ ∈ S) else false) n

private lemma finsetToBitMask_lt {n : ℕ} (S : Finset (Fin n)) :
    finsetToBitMask S < 2 ^ n :=
  maskOfPred_lt _ n

private lemma bitMaskToFinset_finsetToBitMask {n : ℕ} (S : Finset (Fin n)) :
    bitMaskToFinset n (finsetToBitMask S) = S := by
  ext q
  simp [mem_bitMaskToFinset, finsetToBitMask, bitAt_maskOfPred, q.isLt]

/-! ### Generic Table-to-DFA Semantic Bridge -/

private def TableMatches {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (numLetters : ℕ) (tbl : List (List ℕ)) (idx : α → ℕ) (letOf : ℕ → α) : Prop :=
  (∀ a : α, idx a < numLetters ∧ letOf (idx a) = a) ∧
  (∀ i : ℕ, i < numLetters → ∀ q : Fin n, (A.δ q (letOf i)).val = stepState tbl i q.val)

private lemma tableMatches_delta_idx {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) (a : α) (q : Fin n) :
    (A.δ q a).val = stepState tbl (idx a) q.val := by
  have h1 := hM.1 a
  have h2 := hM.2 (idx a) h1.1 q
  rw [h1.2] at h2
  exact h2

private lemma validWord_map_idx {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) (u : List α) :
    validWord numLetters (u.map idx) = true := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, validWord, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨(hM.1 a).1, ih⟩

private lemma map_letOf_map_idx {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) (u : List α) :
    (u.map idx).map letOf = u := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, (hM.1 a).2, ih]

private lemma evalState_eq_evalWord {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    (w : List ℕ) (hw : validWord numLetters w = true) (q : Fin n) :
    evalState tbl w q.val = (evalWord A q (w.map letOf)).val := by
  induction w generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [validWord, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [evalState, List.map_cons, evalWord_cons]
    rw [← hM.2 a hw.1 q]
    exact ih hw.2 (A.δ q (letOf a))

private lemma bitMaskToFinset_fwdStep {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {i : ℕ} (hi : i < numLetters) (m : ℕ) :
    bitMaskToFinset n (fwdStep n tbl i m) = imgSet A [letOf i] (bitMaskToFinset n m) := by
  ext y
  rw [mem_bitMaskToFinset, mem_imgSet]
  unfold fwdStep
  rw [bitAt_maskOfPred, decide_eq_true y.isLt, Bool.true_and]
  unfold hasFwdBit
  constructor
  · intro h
    obtain ⟨q, hqn, hq⟩ := anyBelow_sound n _ h
    simp only [Bool.and_eq_true, beq_iff_eq] at hq
    refine ⟨⟨q, hqn⟩, mem_bitMaskToFinset.mpr hq.1, ?_⟩
    rw [evalWord_singleton]
    apply Fin.ext
    rw [hM.2 i hi ⟨q, hqn⟩]
    exact hq.2
  · rintro ⟨q, hqm, hqy⟩
    rw [mem_bitMaskToFinset] at hqm
    rw [evalWord_singleton] at hqy
    refine anyBelow_of_exists n _ q.isLt ?_
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨hqm, ?_⟩
    rw [← hM.2 i hi q, hqy]

private lemma evalFwd_singleton (n : ℕ) (tbl : List (List ℕ)) (a m : ℕ) :
    evalFwd n tbl [a] m = fwdStep n tbl a m := rfl

private lemma evalFwd_append (n : ℕ) (tbl : List (List ℕ)) (u v : List ℕ) (m : ℕ) :
    evalFwd n tbl (u ++ v) m = evalFwd n tbl v (evalFwd n tbl u m) := by
  induction u generalizing m with
  | nil => rfl
  | cons a t ih => exact ih (fwdStep n tbl a m)

private lemma evalFwd_lt (n : ℕ) (tbl : List (List ℕ)) (w : List ℕ) (m : ℕ) (hm : m < 2 ^ n) :
    evalFwd n tbl w m < 2 ^ n := by
  induction w generalizing m with
  | nil => exact hm
  | cons a t ih => exact ih (fwdStep n tbl a m) (maskOfPred_lt _ n)

private lemma bitMaskToFinset_evalFwd {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    (w : List ℕ) (hw : validWord numLetters w = true) (m : ℕ) :
    bitMaskToFinset n (evalFwd n tbl w m) = imgSet A (w.map letOf) (bitMaskToFinset n m) := by
  induction w generalizing m with
  | nil => simp [evalFwd, imgSet_nil]
  | cons a u ih =>
    simp only [validWord, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [evalFwd, List.map_cons]
    rw [imgSet_cons, ih hw.2 (fwdStep n tbl a m), bitMaskToFinset_fwdStep hM hw.1 m]

private lemma bitMaskToFinset_evalFwd_encode {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) (u : List α) :
    bitMaskToFinset n (evalFwd n tbl (u.map idx) (2 ^ n - 1)) = imgSet A u Finset.univ := by
  rw [bitMaskToFinset_evalFwd hM (u.map idx) (validWord_map_idx hM u) (2 ^ n - 1),
    map_letOf_map_idx hM u, bitMaskToFinset_full n]

private lemma fwdDist_le_length {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) {dist : List ℕ}
    (hfwd : checkFwdDist n numLetters tbl dist = true) (u : List α) :
    nthNat dist (evalFwd n tbl (u.map idx) (2 ^ n - 1)) 99 ≤ u.length := by
  unfold checkFwdDist at hfwd
  simp only [Bool.and_eq_true, beq_iff_eq] at hfwd
  obtain ⟨hinit, hstep⟩ := hfwd
  have hfull_lt : 2 ^ n - 1 < 2 ^ n := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
    omega
  refine List.reverseRecOn u ?_ ?_
  · simp only [List.map_nil, evalFwd, List.length_nil]
    omega
  · intro t a ih
    rw [List.map_append, List.map_singleton, evalFwd_append, evalFwd_singleton,
      List.length_append, List.length_singleton]
    have hmt : evalFwd n tbl (t.map idx) (2 ^ n - 1) < 2 ^ n :=
      evalFwd_lt n tbl (t.map idx) (2 ^ n - 1) hfull_lt
    have ha_lt : idx a < numLetters := (hM.1 a).1
    have hlip := allBelow_sound numLetters _ (allBelow_sound (2 ^ n) _ hstep _ hmt) (idx a) ha_lt
    simp only [decide_eq_true_eq] at hlip
    omega

private lemma bitMaskToFinset_preStep {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {i : ℕ} (hi : i < numLetters) (m : ℕ) :
    bitMaskToFinset n (preStep n tbl i m) = preimgSet A [letOf i] (bitMaskToFinset n m) := by
  ext q
  rw [mem_bitMaskToFinset, mem_preimgSet, mem_bitMaskToFinset, evalWord_singleton]
  unfold preStep
  rw [bitAt_maskOfPred, decide_eq_true q.isLt, Bool.true_and, hM.2 i hi q]

private lemma evalPreRev_singleton (n : ℕ) (tbl : List (List ℕ)) (a m : ℕ) :
    evalPreRev n tbl [a] m = preStep n tbl a m := rfl

private lemma evalPreRev_append (n : ℕ) (tbl : List (List ℕ)) (u v : List ℕ) (m : ℕ) :
    evalPreRev n tbl (u ++ v) m = evalPreRev n tbl v (evalPreRev n tbl u m) := by
  induction u generalizing m with
  | nil => rfl
  | cons a t ih => exact ih (preStep n tbl a m)

private lemma evalPreRev_lt (n : ℕ) (tbl : List (List ℕ)) (w : List ℕ) (m : ℕ) (hm : m < 2 ^ n) :
    evalPreRev n tbl w m < 2 ^ n := by
  induction w generalizing m with
  | nil => exact hm
  | cons a t ih => exact ih (preStep n tbl a m) (maskOfPred_lt _ n)

private lemma bitMaskToFinset_evalPreRev {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    (w : List ℕ) (hw : validWord numLetters w = true) (m : ℕ) :
    bitMaskToFinset n (evalPreRev n tbl w m) =
      preimgSet A (w.map letOf).reverse (bitMaskToFinset n m) := by
  induction w generalizing m with
  | nil => simp [evalPreRev, preimgSet_nil]
  | cons a u ih =>
    simp only [validWord, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [evalPreRev, List.map_cons, List.reverse_cons]
    rw [ih hw.2 (preStep n tbl a m), bitMaskToFinset_preStep hM hw.1 m, preimgSet_append]

private lemma bitMaskToFinset_evalPreRev_encode {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) (u : List α) (m : ℕ) :
    bitMaskToFinset n (evalPreRev n tbl (u.reverse.map idx) m) =
      preimgSet A u (bitMaskToFinset n m) := by
  rw [bitMaskToFinset_evalPreRev hM (u.reverse.map idx) (validWord_map_idx hM u.reverse) m,
    map_letOf_map_idx hM u.reverse, List.reverse_reverse]

private lemma preDist_le_length {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {mStar : ℕ} (hmStar : mStar < 2 ^ n) {preDist : List ℕ}
    (hinit : nthNat preDist mStar 99 = 0)
    (hstep : allBelow (2 ^ n) (fun m =>
      allBelow numLetters fun a =>
        decide (nthNat preDist (preStep n tbl a m) 99 ≤ nthNat preDist m 99 + 1)) = true)
    (u : List α) :
    nthNat preDist (evalPreRev n tbl (u.reverse.map idx) mStar) 99 ≤ u.length := by
  induction u with
  | nil =>
    simp only [List.reverse_nil, List.map_nil, evalPreRev, List.length_nil]
    omega
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, evalPreRev_append,
      evalPreRev_singleton, List.length_cons]
    have hmt : evalPreRev n tbl (t.reverse.map idx) mStar < 2 ^ n :=
      evalPreRev_lt n tbl (t.reverse.map idx) mStar hmStar
    have ha_lt : idx a < numLetters := (hM.1 a).1
    have hlip := allBelow_sound numLetters _ (allBelow_sound (2 ^ n) _ hstep _ hmt) (idx a) ha_lt
    simp only [decide_eq_true_eq] at hlip
    omega

private lemma pairDist_le_length {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf) {pairDist : List ℕ}
    (hstep : allBelow n (fun x =>
      allBelow n fun y =>
        allBelow numLetters fun a =>
          decide (nthNat pairDist (x * n + y) 99 ≤
            nthNat pairDist (stepState tbl a x * n + stepState tbl a y) 99 + 1)) = true)
    (u : List α) (x y : Fin n) :
    nthNat pairDist (x.val * n + y.val) 99 ≤
      u.length + nthNat pairDist ((evalWord A x u).val * n + (evalWord A y u).val) 99 := by
  induction u generalizing x y with
  | nil =>
    simp only [List.length_nil, evalWord_nil, zero_add]
    exact le_rfl
  | cons a t ih =>
    simp only [List.length_cons, evalWord_cons]
    have ha_lt : idx a < numLetters := (hM.1 a).1
    have hlip := allBelow_sound numLetters _
      (allBelow_sound n _ (allBelow_sound n _ hstep x.val x.isLt) y.val y.isLt) (idx a) ha_lt
    simp only [decide_eq_true_eq] at hlip
    rw [← tableMatches_delta_idx hM a x, ← tableMatches_delta_idx hM a y] at hlip
    have hih := ih (A.δ x a) (A.δ y a)
    omega

/-! ### Master Certificate-to-Semantics Lifting Theorems -/

private lemma hasExactRankThreshold_of_cert {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {dist : List ℕ} (hfwd : checkFwdDist n numLetters tbl dist = true)
    {r k : ℕ} {w : List ℕ}
    (hcert : checkRankExact n numLetters tbl dist r k w = true) :
    HasExactRankThreshold A r k := by
  unfold checkRankExact at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  obtain ⟨hval, hlen, hpop, hlow⟩ := hcert
  constructor
  · refine ⟨w.map letOf, by simp [hlen], ?_⟩
    rw [← bitMaskToFinset_full n, ← bitMaskToFinset_evalFwd hM w hval (2 ^ n - 1),
      ← popcount_eq_card_bitMaskToFinset]
    exact hpop
  · intro u hu
    set m := evalFwd n tbl (u.map idx) (2 ^ n - 1)
    have hfull_lt : 2 ^ n - 1 < 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
    have hm_lt : m < 2 ^ n := evalFwd_lt n tbl (u.map idx) (2 ^ n - 1) hfull_lt
    have hm_set : bitMaskToFinset n m = imgSet A u Finset.univ := bitMaskToFinset_evalFwd_encode hM u
    have hcard : popcount n m ≤ r := by
      rw [popcount_eq_card_bitMaskToFinset, hm_set]
      exact hu
    have hchk := allBelow_sound (2 ^ n) _ hlow m hm_lt
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hk_le : k ≤ nthNat dist m 99 := by
      rcases hchk with hgt | hle
      · omega
      · exact hle
    exact le_trans hk_le (fwdDist_le_length hM hfwd u)

private lemma hasExactResetThreshold_of_cert {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {dist : List ℕ} (hfwd : checkFwdDist n numLetters tbl dist = true)
    {k t : ℕ} {w : List ℕ}
    (hcert : checkSyncExact n numLetters tbl dist k t w = true) :
    HasExactResetThreshold A k := by
  unfold checkSyncExact at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  obtain ⟨hval, hlen, ht_lt, hhit, hlow⟩ := hcert
  constructor
  · refine ⟨w.map letOf, by simp [hlen], ?_⟩
    unfold IsSyncWord
    rw [← bitMaskToFinset_full n, ← bitMaskToFinset_evalFwd hM w hval (2 ^ n - 1), hhit,
      bitMaskToFinset_two_pow ⟨t, ht_lt⟩, Finset.card_singleton]
  · intro u hu
    unfold IsSyncWord at hu
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hu
    set m := evalFwd n tbl (u.map idx) (2 ^ n - 1)
    have hfull_lt : 2 ^ n - 1 < 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
    have hm_lt : m < 2 ^ n := evalFwd_lt n tbl (u.map idx) (2 ^ n - 1) hfull_lt
    have hpow_lt : 2 ^ q.val < 2 ^ n := by
      have h1 : q.val + 1 ≤ n := q.isLt
      have h2 : 2 ^ (q.val + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) h1
      have h3 : 2 ^ (q.val + 1) = 2 ^ q.val * 2 := pow_succ 2 q.val
      have hpos : 0 < 2 ^ q.val := Nat.pow_pos (by omega)
      omega
    have hm_eq : m = 2 ^ q.val := by
      refine eq_of_bitAt_eq n m (2 ^ q.val) hm_lt hpow_lt fun j hj => ?_
      have hm_set : bitMaskToFinset n m = imgSet A u Finset.univ :=
        bitMaskToFinset_evalFwd_encode hM u
      have hset : bitMaskToFinset n m = bitMaskToFinset n (2 ^ q.val) := by
        rw [hm_set, hq, bitMaskToFinset_two_pow q]
      have hmem : (⟨j, hj⟩ : Fin n) ∈ bitMaskToFinset n m ↔
          (⟨j, hj⟩ : Fin n) ∈ bitMaskToFinset n (2 ^ q.val) := by rw [hset]
      rw [mem_bitMaskToFinset, mem_bitMaskToFinset] at hmem
      cases hb1 : bitAt m j <;> cases hb2 : bitAt (2 ^ q.val) j
      · rfl
      · exact absurd (hmem.mpr hb2) (by rw [hb1]; decide)
      · exact absurd (hmem.mp hb1) (by rw [hb2]; decide)
      · rfl
    have hchk := allBelow_sound n _ hlow q.val q.isLt
    simp only [decide_eq_true_eq] at hchk
    have hle := fwdDist_le_length hM hfwd u
    change nthNat dist m 99 ≤ u.length at hle
    rw [hm_eq] at hle
    exact le_trans hchk hle

private lemma hasExactAvoidingThreshold_of_cert {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {dist : List ℕ} (hfwd : checkFwdDist n numLetters tbl dist = true)
    (q : Fin n) {k : ℕ} {w : List ℕ}
    (hcert : checkAvoidExact n numLetters tbl dist q.val k w = true) :
    HasExactAvoidingThreshold A q k := by
  unfold checkAvoidExact at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨hval, hlen, hnotbit, hlow⟩ := hcert
  have hbit_f : bitAt (evalFwd n tbl w (2 ^ n - 1)) q.val = false := by
    cases h : bitAt (evalFwd n tbl w (2 ^ n - 1)) q.val
    · rfl
    · simp [h] at hnotbit
  constructor
  · refine ⟨w.map letOf, by simp [hlen], ?_⟩
    unfold IsAvoidWord
    rw [← bitMaskToFinset_full n, ← bitMaskToFinset_evalFwd hM w hval (2 ^ n - 1),
      mem_bitMaskToFinset, hbit_f]
    decide
  · intro u hu
    unfold IsAvoidWord at hu
    set m := evalFwd n tbl (u.map idx) (2 ^ n - 1)
    have hfull_lt : 2 ^ n - 1 < 2 ^ n := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
      omega
    have hm_lt : m < 2 ^ n := evalFwd_lt n tbl (u.map idx) (2 ^ n - 1) hfull_lt
    have hm_set : bitMaskToFinset n m = imgSet A u Finset.univ := bitMaskToFinset_evalFwd_encode hM u
    have hbit_false : bitAt m q.val = false := by
      cases hb : bitAt m q.val with
      | false => rfl
      | true =>
        exfalso
        apply hu
        rw [← hm_set, mem_bitMaskToFinset]
        exact hb
    have hchk := allBelow_sound (2 ^ n) _ hlow m hm_lt
    simp only [hbit_false, Bool.false_or, decide_eq_true_eq] at hchk
    exact le_trans hchk (fwdDist_le_length hM hfwd u)

private lemma hasExactCompThreshold_of_cert {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {pairDist : List ℕ} (hpd : checkPairDist n numLetters tbl pairDist = true)
    {pairWords : List (List ℕ)} (hpw : checkPairWords n numLetters tbl pairWords = true)
    {k d mStar : ℕ}
    (hcert : checkCompExact n pairDist pairWords k d mStar = true) :
    HasExactCompThreshold A k d := by
  unfold checkPairDist at hpd
  simp only [Bool.and_eq_true] at hpd
  obtain ⟨hdiag, hplip⟩ := hpd
  unfold checkPairWords at hpw
  unfold checkCompExact at hcert
  simp only [Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨hup, hmcard, hlo⟩ := hcert
  constructor
  · intro S hScard
    set m := finsetToBitMask S
    have hm_lt : m < 2 ^ n := finsetToBitMask_lt S
    have hS_eq : bitMaskToFinset n m = S := bitMaskToFinset_finsetToBitMask S
    have hm_pop : popcount n m = k := by
      rw [popcount_eq_card_bitMaskToFinset, hS_eq, hScard]
    have hchk := allBelow_sound (2 ^ n) _ hup m hm_lt
    rw [ite_eq_left hm_pop] at hchk
    obtain ⟨x, hxlt, hchkx⟩ := anyBelow_sound n _ hchk
    obtain ⟨y, hylt, hchky⟩ := anyBelow_sound n _ hchkx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchky
    obtain ⟨hxy, hmx, hmy, hwlen⟩ := hchky
    have hpw_xy := allBelow_sound n _ (allBelow_sound n _ hpw x hxlt) y hylt
    simp only [hxy, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hpw_xy
    obtain ⟨hval, hmerge⟩ := hpw_xy
    set w := nthListNat pairWords (x * n + y)
    refine ⟨w.map letOf, by simp [hwlen], ?_⟩
    rw [isCompWord_iff_exists_pair]
    have hxS : (⟨x, hxlt⟩ : Fin n) ∈ S := by
      rw [← hS_eq, mem_bitMaskToFinset]
      exact hmx
    have hyS : (⟨y, hylt⟩ : Fin n) ∈ S := by
      rw [← hS_eq, mem_bitMaskToFinset]
      exact hmy
    refine ⟨⟨x, hxlt⟩, hxS, ⟨y, hylt⟩, hyS, fun heq => by have hxy_eq : x = y := congrArg Fin.val heq; omega, ?_⟩
    apply Fin.ext
    rw [← evalState_eq_evalWord hM w hval ⟨x, hxlt⟩, ← evalState_eq_evalWord hM w hval ⟨y, hylt⟩]
    exact hmerge
  · refine ⟨bitMaskToFinset n mStar, ?_, ?_⟩
    · rw [← popcount_eq_card_bitMaskToFinset, hmcard]
    · intro u hu
      rw [isCompWord_iff_exists_pair] at hu
      obtain ⟨x, hx, y, hy, hne, heq⟩ := hu
      rw [mem_bitMaskToFinset] at hx hy
      have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have hchk := allBelow_sound n _ (allBelow_sound n _ hlo x.val x.isLt) y.val y.isLt
      have hcond :
          bitAt mStar x.val = true ∧ bitAt mStar y.val = true ∧ decide (x.val ≠ y.val) = true :=
        ⟨hx, hy, decide_eq_true hne_val⟩
      rw [ite_eq_left hcond, decide_eq_true_eq] at hchk
      have hle := pairDist_le_length hM hplip u x y
      rw [heq] at hle
      have hzero := allBelow_sound n _ hdiag (evalWord A y u).val (evalWord A y u).isLt
      simp only [beq_iff_eq] at hzero
      rw [hzero, add_zero] at hle
      exact le_trans hchk hle

private lemma hasExactExtThreshold_of_cert {n : ℕ} {α : Type*} {A : DFA (Fin n) α}
    {numLetters : ℕ} {tbl : List (List ℕ)} {idx : α → ℕ} {letOf : ℕ → α}
    (hM : TableMatches A numLetters tbl idx letOf)
    {extWords : List (List ℕ)} {s d mStar : ℕ} {preDist : List ℕ}
    (hcert : checkExtExact n numLetters tbl extWords s d mStar preDist = true) :
    HasExactExtThreshold A s d := by
  unfold checkExtExact at hcert
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcert
  obtain ⟨hup, hmStar_lt, hmcard, hinit, hstep, hlow⟩ := hcert
  constructor
  · intro S hScard
    set m := finsetToBitMask S
    have hm_lt : m < 2 ^ n := finsetToBitMask_lt S
    have hS_eq : bitMaskToFinset n m = S := bitMaskToFinset_finsetToBitMask S
    have hm_pop : popcount n m = s := by
      rw [popcount_eq_card_bitMaskToFinset, hS_eq, hScard]
    have hchk := allBelow_sound (2 ^ n) _ hup m hm_lt
    rw [ite_eq_left hm_pop] at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hval, hwlen, hgrow⟩ := hchk
    set w := nthListNat extWords m
    refine ⟨(w.map letOf).reverse, by simp [hwlen], ?_⟩
    unfold IsExtWord
    rw [← hS_eq, ← bitMaskToFinset_evalPreRev hM w hval m,
      ← popcount_eq_card_bitMaskToFinset n m,
      ← popcount_eq_card_bitMaskToFinset n (evalPreRev n tbl w m), hm_pop]
    exact hgrow
  · refine ⟨bitMaskToFinset n mStar, ?_, ?_⟩
    · rw [← popcount_eq_card_bitMaskToFinset, hmcard]
    · intro u hu
      unfold IsExtWord at hu
      set m' := evalPreRev n tbl (u.reverse.map idx) mStar
      have hm'_lt : m' < 2 ^ n := evalPreRev_lt n tbl (u.reverse.map idx) mStar hmStar_lt
      have hm'_set : bitMaskToFinset n m' = preimgSet A u (bitMaskToFinset n mStar) :=
        bitMaskToFinset_evalPreRev_encode hM u mStar
      have hcard_gt : s < popcount n m' := by
        rw [popcount_eq_card_bitMaskToFinset, hm'_set]
        rw [← popcount_eq_card_bitMaskToFinset, hmcard] at hu
        exact hu
      have hchk := allBelow_sound (2 ^ n) _ hlow m' hm'_lt
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hchk
      have hd_le : d ≤ nthNat preDist m' 99 := by
        rcases hchk with hle | hge
        · omega
        · exact hge
      exact le_trans hd_le (preDist_le_length hM hmStar_lt hinit hstep u)

/-! ### Alphabet Encodings and Table-Matching Proofs for the Eight Named Examples -/

private def boolIdx : Bool → ℕ
  | false => 0
  | true => 1

private def boolOf : ℕ → Bool
  | 0 => false
  | _ => true

private lemma bool_roundtrip (c : Bool) : boolIdx c < 2 ∧ boolOf (boolIdx c) = c := by
  cases c <;> decide

private def fin3Idx (c : Fin 3) : ℕ := c.val

private def fin3Of : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ => 2

private lemma fin3_roundtrip (c : Fin 3) : fin3Idx c < 3 ∧ fin3Of (fin3Idx c) = c := by
  fin_cases c <;> decide

private lemma b3_matches : TableMatches b3DFA 2 b3Tbl boolIdx boolOf := by
  refine ⟨bool_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma t31_matches : TableMatches t31DFA 3 t31Tbl fin3Idx fin3Of := by
  refine ⟨fin3_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma t32_matches : TableMatches t32DFA 3 t32Tbl fin3Idx fin3Of := by
  refine ⟨fin3_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma cpr4_matches : TableMatches cpr4DFA 2 cpr4Tbl boolIdx boolOf := by
  refine ⟨bool_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma t41_matches : TableMatches t41DFA 3 t41Tbl fin3Idx fin3Of := by
  refine ⟨fin3_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma t42_matches : TableMatches t42DFA 3 t42Tbl fin3Idx fin3Of := by
  refine ⟨fin3_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma roman5_matches : TableMatches roman5DFA 3 roman5Tbl fin3Idx fin3Of := by
  refine ⟨fin3_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma kari6_matches : TableMatches kari6DFA 2 kari6Tbl boolIdx boolOf := by
  refine ⟨bool_roundtrip, fun i hi q => ?_⟩
  interval_cases i <;> fin_cases q <;> decide

private lemma b3_full_profile_aux :
    HasExactResetThreshold b3DFA 4 ∧
    (HasExactRankThreshold b3DFA 3 0 ∧ HasExactRankThreshold b3DFA 2 1 ∧
      HasExactRankThreshold b3DFA 1 4) ∧
    (HasExactCompThreshold b3DFA 2 3 ∧ HasExactCompThreshold b3DFA 3 1) ∧
    (HasExactExtThreshold b3DFA 1 2 ∧ HasExactExtThreshold b3DFA 2 3) ∧
    (HasExactAvoidingThreshold b3DFA 0 3 ∧ HasExactAvoidingThreshold b3DFA 1 2 ∧
      HasExactAvoidingThreshold b3DFA 2 1) :=
  ⟨hasExactResetThreshold_of_cert b3_matches b3_fwd_ok b3_sync_ok,
   ⟨hasExactRankThreshold_of_cert b3_matches b3_fwd_ok b3_rank_3_ok,
    hasExactRankThreshold_of_cert b3_matches b3_fwd_ok b3_rank_2_ok,
    hasExactRankThreshold_of_cert b3_matches b3_fwd_ok b3_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert b3_matches b3_pairDist_ok b3_pairWords_ok b3_comp_2_ok,
    hasExactCompThreshold_of_cert b3_matches b3_pairDist_ok b3_pairWords_ok b3_comp_3_ok⟩,
   ⟨hasExactExtThreshold_of_cert b3_matches b3_ext_1_ok,
    hasExactExtThreshold_of_cert b3_matches b3_ext_2_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert b3_matches b3_fwd_ok 0 b3_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert b3_matches b3_fwd_ok 1 b3_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert b3_matches b3_fwd_ok 2 b3_avoid_2_ok⟩⟩

private lemma t31_full_profile_aux :
    HasExactResetThreshold t31DFA 4 ∧
    (HasExactRankThreshold t31DFA 3 0 ∧ HasExactRankThreshold t31DFA 2 1 ∧
      HasExactRankThreshold t31DFA 1 4) ∧
    (HasExactCompThreshold t31DFA 2 3 ∧ HasExactCompThreshold t31DFA 3 1) ∧
    (HasExactExtThreshold t31DFA 1 2 ∧ HasExactExtThreshold t31DFA 2 3) ∧
    (HasExactAvoidingThreshold t31DFA 0 2 ∧ HasExactAvoidingThreshold t31DFA 1 1 ∧
      HasExactAvoidingThreshold t31DFA 2 3) :=
  ⟨hasExactResetThreshold_of_cert t31_matches t31_fwd_ok t31_sync_ok,
   ⟨hasExactRankThreshold_of_cert t31_matches t31_fwd_ok t31_rank_3_ok,
    hasExactRankThreshold_of_cert t31_matches t31_fwd_ok t31_rank_2_ok,
    hasExactRankThreshold_of_cert t31_matches t31_fwd_ok t31_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert t31_matches t31_pairDist_ok t31_pairWords_ok t31_comp_2_ok,
    hasExactCompThreshold_of_cert t31_matches t31_pairDist_ok t31_pairWords_ok t31_comp_3_ok⟩,
   ⟨hasExactExtThreshold_of_cert t31_matches t31_ext_1_ok,
    hasExactExtThreshold_of_cert t31_matches t31_ext_2_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert t31_matches t31_fwd_ok 0 t31_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert t31_matches t31_fwd_ok 1 t31_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert t31_matches t31_fwd_ok 2 t31_avoid_2_ok⟩⟩

private lemma t32_full_profile_aux :
    HasExactResetThreshold t32DFA 4 ∧
    (HasExactRankThreshold t32DFA 3 0 ∧ HasExactRankThreshold t32DFA 2 1 ∧
      HasExactRankThreshold t32DFA 1 4) ∧
    (HasExactCompThreshold t32DFA 2 3 ∧ HasExactCompThreshold t32DFA 3 1) ∧
    (HasExactExtThreshold t32DFA 1 3 ∧ HasExactExtThreshold t32DFA 2 3) ∧
    (HasExactAvoidingThreshold t32DFA 0 3 ∧ HasExactAvoidingThreshold t32DFA 1 2 ∧
      HasExactAvoidingThreshold t32DFA 2 1) :=
  ⟨hasExactResetThreshold_of_cert t32_matches t32_fwd_ok t32_sync_ok,
   ⟨hasExactRankThreshold_of_cert t32_matches t32_fwd_ok t32_rank_3_ok,
    hasExactRankThreshold_of_cert t32_matches t32_fwd_ok t32_rank_2_ok,
    hasExactRankThreshold_of_cert t32_matches t32_fwd_ok t32_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert t32_matches t32_pairDist_ok t32_pairWords_ok t32_comp_2_ok,
    hasExactCompThreshold_of_cert t32_matches t32_pairDist_ok t32_pairWords_ok t32_comp_3_ok⟩,
   ⟨hasExactExtThreshold_of_cert t32_matches t32_ext_1_ok,
    hasExactExtThreshold_of_cert t32_matches t32_ext_2_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert t32_matches t32_fwd_ok 0 t32_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert t32_matches t32_fwd_ok 1 t32_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert t32_matches t32_fwd_ok 2 t32_avoid_2_ok⟩⟩

private lemma cpr4_full_profile_aux :
    HasExactResetThreshold cpr4DFA 9 ∧
    (HasExactRankThreshold cpr4DFA 4 0 ∧ HasExactRankThreshold cpr4DFA 3 1 ∧
      HasExactRankThreshold cpr4DFA 2 4 ∧ HasExactRankThreshold cpr4DFA 1 9) ∧
    (HasExactCompThreshold cpr4DFA 2 6 ∧ HasExactCompThreshold cpr4DFA 3 3 ∧
      HasExactCompThreshold cpr4DFA 4 1) ∧
    (HasExactExtThreshold cpr4DFA 1 4 ∧ HasExactExtThreshold cpr4DFA 2 4 ∧
      HasExactExtThreshold cpr4DFA 3 6) ∧
    (HasExactAvoidingThreshold cpr4DFA 0 6 ∧ HasExactAvoidingThreshold cpr4DFA 1 2 ∧
      HasExactAvoidingThreshold cpr4DFA 2 3 ∧ HasExactAvoidingThreshold cpr4DFA 3 1) :=
  ⟨hasExactResetThreshold_of_cert cpr4_matches cpr4_fwd_ok cpr4_sync_ok,
   ⟨hasExactRankThreshold_of_cert cpr4_matches cpr4_fwd_ok cpr4_rank_4_ok,
    hasExactRankThreshold_of_cert cpr4_matches cpr4_fwd_ok cpr4_rank_3_ok,
    hasExactRankThreshold_of_cert cpr4_matches cpr4_fwd_ok cpr4_rank_2_ok,
    hasExactRankThreshold_of_cert cpr4_matches cpr4_fwd_ok cpr4_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert cpr4_matches cpr4_pairDist_ok cpr4_pairWords_ok cpr4_comp_2_ok,
    hasExactCompThreshold_of_cert cpr4_matches cpr4_pairDist_ok cpr4_pairWords_ok cpr4_comp_3_ok,
    hasExactCompThreshold_of_cert cpr4_matches cpr4_pairDist_ok cpr4_pairWords_ok cpr4_comp_4_ok⟩,
   ⟨hasExactExtThreshold_of_cert cpr4_matches cpr4_ext_1_ok,
    hasExactExtThreshold_of_cert cpr4_matches cpr4_ext_2_ok,
    hasExactExtThreshold_of_cert cpr4_matches cpr4_ext_3_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert cpr4_matches cpr4_fwd_ok 0 cpr4_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert cpr4_matches cpr4_fwd_ok 1 cpr4_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert cpr4_matches cpr4_fwd_ok 2 cpr4_avoid_2_ok,
    hasExactAvoidingThreshold_of_cert cpr4_matches cpr4_fwd_ok 3 cpr4_avoid_3_ok⟩⟩

private lemma t41_full_profile_aux :
    HasExactResetThreshold t41DFA 9 ∧
    (HasExactRankThreshold t41DFA 4 0 ∧ HasExactRankThreshold t41DFA 3 1 ∧
      HasExactRankThreshold t41DFA 2 4 ∧ HasExactRankThreshold t41DFA 1 9) ∧
    (HasExactCompThreshold t41DFA 2 6 ∧ HasExactCompThreshold t41DFA 3 3 ∧
      HasExactCompThreshold t41DFA 4 1) ∧
    (HasExactExtThreshold t41DFA 1 3 ∧ HasExactExtThreshold t41DFA 2 4 ∧
      HasExactExtThreshold t41DFA 3 6) ∧
    (HasExactAvoidingThreshold t41DFA 0 3 ∧ HasExactAvoidingThreshold t41DFA 1 6 ∧
      HasExactAvoidingThreshold t41DFA 2 2 ∧ HasExactAvoidingThreshold t41DFA 3 1) :=
  ⟨hasExactResetThreshold_of_cert t41_matches t41_fwd_ok t41_sync_ok,
   ⟨hasExactRankThreshold_of_cert t41_matches t41_fwd_ok t41_rank_4_ok,
    hasExactRankThreshold_of_cert t41_matches t41_fwd_ok t41_rank_3_ok,
    hasExactRankThreshold_of_cert t41_matches t41_fwd_ok t41_rank_2_ok,
    hasExactRankThreshold_of_cert t41_matches t41_fwd_ok t41_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert t41_matches t41_pairDist_ok t41_pairWords_ok t41_comp_2_ok,
    hasExactCompThreshold_of_cert t41_matches t41_pairDist_ok t41_pairWords_ok t41_comp_3_ok,
    hasExactCompThreshold_of_cert t41_matches t41_pairDist_ok t41_pairWords_ok t41_comp_4_ok⟩,
   ⟨hasExactExtThreshold_of_cert t41_matches t41_ext_1_ok,
    hasExactExtThreshold_of_cert t41_matches t41_ext_2_ok,
    hasExactExtThreshold_of_cert t41_matches t41_ext_3_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert t41_matches t41_fwd_ok 0 t41_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert t41_matches t41_fwd_ok 1 t41_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert t41_matches t41_fwd_ok 2 t41_avoid_2_ok,
    hasExactAvoidingThreshold_of_cert t41_matches t41_fwd_ok 3 t41_avoid_3_ok⟩⟩

private lemma t42_full_profile_aux :
    HasExactResetThreshold t42DFA 9 ∧
    (HasExactRankThreshold t42DFA 4 0 ∧ HasExactRankThreshold t42DFA 3 1 ∧
      HasExactRankThreshold t42DFA 2 4 ∧ HasExactRankThreshold t42DFA 1 9) ∧
    (HasExactCompThreshold t42DFA 2 6 ∧ HasExactCompThreshold t42DFA 3 3 ∧
      HasExactCompThreshold t42DFA 4 1) ∧
    (HasExactExtThreshold t42DFA 1 3 ∧ HasExactExtThreshold t42DFA 2 4 ∧
      HasExactExtThreshold t42DFA 3 4) ∧
    (HasExactAvoidingThreshold t42DFA 0 4 ∧ HasExactAvoidingThreshold t42DFA 1 1 ∧
      HasExactAvoidingThreshold t42DFA 2 3 ∧ HasExactAvoidingThreshold t42DFA 3 2) :=
  ⟨hasExactResetThreshold_of_cert t42_matches t42_fwd_ok t42_sync_ok,
   ⟨hasExactRankThreshold_of_cert t42_matches t42_fwd_ok t42_rank_4_ok,
    hasExactRankThreshold_of_cert t42_matches t42_fwd_ok t42_rank_3_ok,
    hasExactRankThreshold_of_cert t42_matches t42_fwd_ok t42_rank_2_ok,
    hasExactRankThreshold_of_cert t42_matches t42_fwd_ok t42_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert t42_matches t42_pairDist_ok t42_pairWords_ok t42_comp_2_ok,
    hasExactCompThreshold_of_cert t42_matches t42_pairDist_ok t42_pairWords_ok t42_comp_3_ok,
    hasExactCompThreshold_of_cert t42_matches t42_pairDist_ok t42_pairWords_ok t42_comp_4_ok⟩,
   ⟨hasExactExtThreshold_of_cert t42_matches t42_ext_1_ok,
    hasExactExtThreshold_of_cert t42_matches t42_ext_2_ok,
    hasExactExtThreshold_of_cert t42_matches t42_ext_3_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert t42_matches t42_fwd_ok 0 t42_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert t42_matches t42_fwd_ok 1 t42_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert t42_matches t42_fwd_ok 2 t42_avoid_2_ok,
    hasExactAvoidingThreshold_of_cert t42_matches t42_fwd_ok 3 t42_avoid_3_ok⟩⟩

private lemma roman5_full_profile_aux :
    HasExactResetThreshold roman5DFA 16 ∧
    (HasExactRankThreshold roman5DFA 5 0 ∧ HasExactRankThreshold roman5DFA 4 1 ∧
      HasExactRankThreshold roman5DFA 3 4 ∧ HasExactRankThreshold roman5DFA 2 9 ∧
      HasExactRankThreshold roman5DFA 1 16) ∧
    (HasExactCompThreshold roman5DFA 2 9 ∧ HasExactCompThreshold roman5DFA 3 6 ∧
      HasExactCompThreshold roman5DFA 4 3 ∧ HasExactCompThreshold roman5DFA 5 1) ∧
    (HasExactExtThreshold roman5DFA 1 3 ∧ HasExactExtThreshold roman5DFA 2 4 ∧
      HasExactExtThreshold roman5DFA 3 7 ∧ HasExactExtThreshold roman5DFA 4 7) ∧
    (HasExactAvoidingThreshold roman5DFA 0 2 ∧ HasExactAvoidingThreshold roman5DFA 1 1 ∧
      HasExactAvoidingThreshold roman5DFA 2 6 ∧ HasExactAvoidingThreshold roman5DFA 3 3 ∧
      HasExactAvoidingThreshold roman5DFA 4 7) :=
  ⟨hasExactResetThreshold_of_cert roman5_matches roman5_fwd_ok roman5_sync_ok,
   ⟨hasExactRankThreshold_of_cert roman5_matches roman5_fwd_ok roman5_rank_5_ok,
    hasExactRankThreshold_of_cert roman5_matches roman5_fwd_ok roman5_rank_4_ok,
    hasExactRankThreshold_of_cert roman5_matches roman5_fwd_ok roman5_rank_3_ok,
    hasExactRankThreshold_of_cert roman5_matches roman5_fwd_ok roman5_rank_2_ok,
    hasExactRankThreshold_of_cert roman5_matches roman5_fwd_ok roman5_rank_1_ok⟩,
   ⟨hasExactCompThreshold_of_cert roman5_matches roman5_pairDist_ok roman5_pairWords_ok roman5_comp_2_ok,
    hasExactCompThreshold_of_cert roman5_matches roman5_pairDist_ok roman5_pairWords_ok roman5_comp_3_ok,
    hasExactCompThreshold_of_cert roman5_matches roman5_pairDist_ok roman5_pairWords_ok roman5_comp_4_ok,
    hasExactCompThreshold_of_cert roman5_matches roman5_pairDist_ok roman5_pairWords_ok roman5_comp_5_ok⟩,
   ⟨hasExactExtThreshold_of_cert roman5_matches roman5_ext_1_ok,
    hasExactExtThreshold_of_cert roman5_matches roman5_ext_2_ok,
    hasExactExtThreshold_of_cert roman5_matches roman5_ext_3_ok,
    hasExactExtThreshold_of_cert roman5_matches roman5_ext_4_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert roman5_matches roman5_fwd_ok 0 roman5_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert roman5_matches roman5_fwd_ok 1 roman5_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert roman5_matches roman5_fwd_ok 2 roman5_avoid_2_ok,
    hasExactAvoidingThreshold_of_cert roman5_matches roman5_fwd_ok 3 roman5_avoid_3_ok,
    hasExactAvoidingThreshold_of_cert roman5_matches roman5_fwd_ok 4 roman5_avoid_4_ok⟩⟩

private lemma kari6_comp_ext_avoid_profile_aux :
    (HasExactCompThreshold kari6DFA 2 11 ∧ HasExactCompThreshold kari6DFA 3 8 ∧
      HasExactCompThreshold kari6DFA 4 6 ∧ HasExactCompThreshold kari6DFA 5 3 ∧
      HasExactCompThreshold kari6DFA 6 1) ∧
    (HasExactExtThreshold kari6DFA 1 4 ∧ HasExactExtThreshold kari6DFA 2 4 ∧
      HasExactExtThreshold kari6DFA 3 7 ∧ HasExactExtThreshold kari6DFA 4 8 ∧
      HasExactExtThreshold kari6DFA 5 8) ∧
    (HasExactAvoidingThreshold kari6DFA 0 7 ∧ HasExactAvoidingThreshold kari6DFA 1 8 ∧
      HasExactAvoidingThreshold kari6DFA 2 6 ∧ HasExactAvoidingThreshold kari6DFA 3 3 ∧
      HasExactAvoidingThreshold kari6DFA 4 1 ∧ HasExactAvoidingThreshold kari6DFA 5 2) :=
  ⟨⟨hasExactCompThreshold_of_cert kari6_matches kari6_pairDist_ok kari6_pairWords_ok kari6_comp_2_ok,
    hasExactCompThreshold_of_cert kari6_matches kari6_pairDist_ok kari6_pairWords_ok kari6_comp_3_ok,
    hasExactCompThreshold_of_cert kari6_matches kari6_pairDist_ok kari6_pairWords_ok kari6_comp_4_ok,
    hasExactCompThreshold_of_cert kari6_matches kari6_pairDist_ok kari6_pairWords_ok kari6_comp_5_ok,
    hasExactCompThreshold_of_cert kari6_matches kari6_pairDist_ok kari6_pairWords_ok kari6_comp_6_ok⟩,
   ⟨hasExactExtThreshold_of_cert kari6_matches kari6_ext_1_ok,
    hasExactExtThreshold_of_cert kari6_matches kari6_ext_2_ok,
    hasExactExtThreshold_of_cert kari6_matches kari6_ext_3_ok,
    hasExactExtThreshold_of_cert kari6_matches kari6_ext_4_ok,
    hasExactExtThreshold_of_cert kari6_matches kari6_ext_5_ok⟩,
   ⟨hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 0 kari6_avoid_0_ok,
    hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 1 kari6_avoid_1_ok,
    hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 2 kari6_avoid_2_ok,
    hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 3 kari6_avoid_3_ok,
    hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 4 kari6_avoid_4_ok,
    hasExactAvoidingThreshold_of_cert kari6_matches kari6_fwd_ok 5 kari6_avoid_5_ok⟩⟩

end CernyAutomata

end SmallProfilesBridge

@[expose] public section

namespace CernyAutomata

/-- **Complete Profile of `B_3` (`n = 3`, binary):**
    `rt = 4`, corank `(0, 1, 4)`, `c_max = (3, 1)`, `e_max = (2, 3)`, `at = (3, 2, 1)`. -/
theorem b3_full_profile :
    HasExactResetThreshold b3DFA 4 ∧
    (HasExactRankThreshold b3DFA 3 0 ∧ HasExactRankThreshold b3DFA 2 1 ∧
      HasExactRankThreshold b3DFA 1 4) ∧
    (HasExactCompThreshold b3DFA 2 3 ∧ HasExactCompThreshold b3DFA 3 1) ∧
    (HasExactExtThreshold b3DFA 1 2 ∧ HasExactExtThreshold b3DFA 2 3) ∧
    (HasExactAvoidingThreshold b3DFA 0 3 ∧ HasExactAvoidingThreshold b3DFA 1 2 ∧
      HasExactAvoidingThreshold b3DFA 2 1) :=
  b3_full_profile_aux

/-- **Complete Profile of `T_{3,1}` (`n = 3`, ternary):**
    `rt = 4`, corank `(0, 1, 4)`, `c_max = (3, 1)`, `e_max = (2, 3)`, `at = (2, 1, 3)`. -/
theorem t31_full_profile :
    HasExactResetThreshold t31DFA 4 ∧
    (HasExactRankThreshold t31DFA 3 0 ∧ HasExactRankThreshold t31DFA 2 1 ∧
      HasExactRankThreshold t31DFA 1 4) ∧
    (HasExactCompThreshold t31DFA 2 3 ∧ HasExactCompThreshold t31DFA 3 1) ∧
    (HasExactExtThreshold t31DFA 1 2 ∧ HasExactExtThreshold t31DFA 2 3) ∧
    (HasExactAvoidingThreshold t31DFA 0 2 ∧ HasExactAvoidingThreshold t31DFA 1 1 ∧
      HasExactAvoidingThreshold t31DFA 2 3) :=
  t31_full_profile_aux

/-- **Complete Profile of `T_{3,2}` (`n = 3`, ternary):**
    `rt = 4`, corank `(0, 1, 4)`, `c_max = (3, 1)`, `e_max = (3, 3)`, `at = (3, 2, 1)`. -/
theorem t32_full_profile :
    HasExactResetThreshold t32DFA 4 ∧
    (HasExactRankThreshold t32DFA 3 0 ∧ HasExactRankThreshold t32DFA 2 1 ∧
      HasExactRankThreshold t32DFA 1 4) ∧
    (HasExactCompThreshold t32DFA 2 3 ∧ HasExactCompThreshold t32DFA 3 1) ∧
    (HasExactExtThreshold t32DFA 1 3 ∧ HasExactExtThreshold t32DFA 2 3) ∧
    (HasExactAvoidingThreshold t32DFA 0 3 ∧ HasExactAvoidingThreshold t32DFA 1 2 ∧
      HasExactAvoidingThreshold t32DFA 2 1) :=
  t32_full_profile_aux

/-- **Complete Profile of `CPR_4` (`n = 4`, binary):**
    `rt = 9`, corank `(0, 1, 4, 9)`, `c_max = (6, 3, 1)`, `e_max = (4, 4, 6)`
    (violating 1-extensibility at `s = 3`), `at = (6, 2, 3, 1)`. -/
theorem cpr4_full_profile :
    HasExactResetThreshold cpr4DFA 9 ∧
    (HasExactRankThreshold cpr4DFA 4 0 ∧ HasExactRankThreshold cpr4DFA 3 1 ∧
      HasExactRankThreshold cpr4DFA 2 4 ∧ HasExactRankThreshold cpr4DFA 1 9) ∧
    (HasExactCompThreshold cpr4DFA 2 6 ∧ HasExactCompThreshold cpr4DFA 3 3 ∧
      HasExactCompThreshold cpr4DFA 4 1) ∧
    (HasExactExtThreshold cpr4DFA 1 4 ∧ HasExactExtThreshold cpr4DFA 2 4 ∧
      HasExactExtThreshold cpr4DFA 3 6) ∧
    (HasExactAvoidingThreshold cpr4DFA 0 6 ∧ HasExactAvoidingThreshold cpr4DFA 1 2 ∧
      HasExactAvoidingThreshold cpr4DFA 2 3 ∧ HasExactAvoidingThreshold cpr4DFA 3 1) :=
  cpr4_full_profile_aux

/-- **Complete Profile of `T_{4,1}` (`n = 4`, ternary):**
    `rt = 9`, corank `(0, 1, 4, 9)`, `c_max = (6, 3, 1)`, `e_max = (3, 4, 6)`
    (violating 1-extensibility at `s = 3`), `at = (3, 6, 2, 1)`. -/
theorem t41_full_profile :
    HasExactResetThreshold t41DFA 9 ∧
    (HasExactRankThreshold t41DFA 4 0 ∧ HasExactRankThreshold t41DFA 3 1 ∧
      HasExactRankThreshold t41DFA 2 4 ∧ HasExactRankThreshold t41DFA 1 9) ∧
    (HasExactCompThreshold t41DFA 2 6 ∧ HasExactCompThreshold t41DFA 3 3 ∧
      HasExactCompThreshold t41DFA 4 1) ∧
    (HasExactExtThreshold t41DFA 1 3 ∧ HasExactExtThreshold t41DFA 2 4 ∧
      HasExactExtThreshold t41DFA 3 6) ∧
    (HasExactAvoidingThreshold t41DFA 0 3 ∧ HasExactAvoidingThreshold t41DFA 1 6 ∧
      HasExactAvoidingThreshold t41DFA 2 2 ∧ HasExactAvoidingThreshold t41DFA 3 1) :=
  t41_full_profile_aux

/-- **Complete Profile of `T_{4,2}` (`n = 4`, ternary):**
    `rt = 9`, corank `(0, 1, 4, 9)`, `c_max = (6, 3, 1)`, `e_max = (3, 4, 4)`,
    `at = (4, 1, 3, 2)`. -/
theorem t42_full_profile :
    HasExactResetThreshold t42DFA 9 ∧
    (HasExactRankThreshold t42DFA 4 0 ∧ HasExactRankThreshold t42DFA 3 1 ∧
      HasExactRankThreshold t42DFA 2 4 ∧ HasExactRankThreshold t42DFA 1 9) ∧
    (HasExactCompThreshold t42DFA 2 6 ∧ HasExactCompThreshold t42DFA 3 3 ∧
      HasExactCompThreshold t42DFA 4 1) ∧
    (HasExactExtThreshold t42DFA 1 3 ∧ HasExactExtThreshold t42DFA 2 4 ∧
      HasExactExtThreshold t42DFA 3 4) ∧
    (HasExactAvoidingThreshold t42DFA 0 4 ∧ HasExactAvoidingThreshold t42DFA 1 1 ∧
      HasExactAvoidingThreshold t42DFA 2 3 ∧ HasExactAvoidingThreshold t42DFA 3 2) :=
  t42_full_profile_aux

/-- **Complete Profile of Roman's `R_5` (`n = 5`, ternary):**
    `rt = 16`, corank `(0, 1, 4, 9, 16)`, `c_max = (9, 6, 3, 1)`, `e_max = (3, 4, 7, 7)`
    (violating 1-extensibility at `s = 3, 4`), `at = (2, 1, 6, 3, 7)`. -/
theorem roman5_full_profile :
    HasExactResetThreshold roman5DFA 16 ∧
    (HasExactRankThreshold roman5DFA 5 0 ∧ HasExactRankThreshold roman5DFA 4 1 ∧
      HasExactRankThreshold roman5DFA 3 4 ∧ HasExactRankThreshold roman5DFA 2 9 ∧
      HasExactRankThreshold roman5DFA 1 16) ∧
    (HasExactCompThreshold roman5DFA 2 9 ∧ HasExactCompThreshold roman5DFA 3 6 ∧
      HasExactCompThreshold roman5DFA 4 3 ∧ HasExactCompThreshold roman5DFA 5 1) ∧
    (HasExactExtThreshold roman5DFA 1 3 ∧ HasExactExtThreshold roman5DFA 2 4 ∧
      HasExactExtThreshold roman5DFA 3 7 ∧ HasExactExtThreshold roman5DFA 4 7) ∧
    (HasExactAvoidingThreshold roman5DFA 0 2 ∧ HasExactAvoidingThreshold roman5DFA 1 1 ∧
      HasExactAvoidingThreshold roman5DFA 2 6 ∧ HasExactAvoidingThreshold roman5DFA 3 3 ∧
      HasExactAvoidingThreshold roman5DFA 4 7) :=
  roman5_full_profile_aux

/-- **Complete Compression, Extension, and Avoiding Profile of Kari's `K_6` (`n = 6`, binary):**
    `c_max = (11, 8, 6, 3, 1)`, `e_max = (4, 4, 7, 8, 8)` (violating 1-extensibility at
    `s = 3, 4, 5`), and `at = (7, 8, 6, 3, 1, 2)` (complementing `kari6_corank_profile` and
    `kari6_exact_rt`). -/
theorem kari6_comp_ext_avoid_profile :
    (HasExactCompThreshold kari6DFA 2 11 ∧ HasExactCompThreshold kari6DFA 3 8 ∧
      HasExactCompThreshold kari6DFA 4 6 ∧ HasExactCompThreshold kari6DFA 5 3 ∧
      HasExactCompThreshold kari6DFA 6 1) ∧
    (HasExactExtThreshold kari6DFA 1 4 ∧ HasExactExtThreshold kari6DFA 2 4 ∧
      HasExactExtThreshold kari6DFA 3 7 ∧ HasExactExtThreshold kari6DFA 4 8 ∧
      HasExactExtThreshold kari6DFA 5 8) ∧
    (HasExactAvoidingThreshold kari6DFA 0 7 ∧ HasExactAvoidingThreshold kari6DFA 1 8 ∧
      HasExactAvoidingThreshold kari6DFA 2 6 ∧ HasExactAvoidingThreshold kari6DFA 3 3 ∧
      HasExactAvoidingThreshold kari6DFA 4 1 ∧ HasExactAvoidingThreshold kari6DFA 5 2) :=
  kari6_comp_ext_avoid_profile_aux

end CernyAutomata
