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

/-!
# Certified Finite DFA Witnesses with Exact Thresholds

Pure-kernel (zero `native_decide`) 1-Lipschitz BFS distance-potential verifier and seven
individual finite DFA witnesses with certified exact thresholds from the companion paper
(this module certifies exact thresholds for each individual automaton; class-wide maxima
in Lean are proved separately only for arbitrary-alphabet sink DFAs `n(n - 1)/2` for
`n ≥ 2` in `Basic.lean` and binary sink DFAs for `n = 2..5` in `Sink5Bound.lean`, not for
`n = 6` binary sink or the Eulerian/avoiding classes):

- **Verified bitmask distance-potential engine (`stepMask`, `evalMask`, `evalMask_dist_le`,
  `sync_lower_of_distCert`, `avoid_lower_of_distCert`)**: proves soundness of any 1-Lipschitz
  subset-bitmask distance table `dist : Array ℕ` satisfying `dist[2^n - 1] = 0`,
  `dist[stepMask A m a] ≤ dist[m] + 1`, and the target-mask lower-bound condition (`dist[m] ≥ B`
  for every singleton target mask `m`, or every `q`-avoiding target mask `m` respectively),
  certifying universal lower bounds `≥ B` on $\operatorname{rt}(\mathcal{A})$ and
  $\operatorname{at}(\mathcal{A}, q)$ inside the Lean 4 kernel; exactness is then proved by
  pairing each lower bound with an explicit witness word attaining length `B`.
- **Binary Eulerian $n = 4$ witnesses (refuting the naive bound `4`):**
  - `eul4Witness1`: $a = (0, 0, 3, 2)$, $b = (1, 2, 3, 1)$ — certified `IsEulerian` and
    exact $\operatorname{rt} = 5$ (attained by `abaab`).
  - `eul4Witness2`: $a = (0, 2, 0, 3)$, $b = (1, 1, 3, 2)$ — certified `IsEulerian` and
    exact $\operatorname{rt} = 5$ (attained by `aabaa`).
- **Ternary $n = 3$ avoiding witness $\mathcal{T}_3^{\mathrm{av}}$:**
  $a = (1, 0, 0)$, $b = (0, 2, 1)$, $c = (0, 1, 0)$ — certified exact
  $\operatorname{at}(\mathcal{T}_3^{\mathrm{av}}, 0) = 4 = 2n - 2$ (attained by `abca`)
  and exact $\operatorname{rt}(\mathcal{T}_3^{\mathrm{av}}) = 3$ (attained by `abc`).
- **Binary Eulerian $n = 6$ witness:**
  `eul6Witness`: $a = (0, 1, 3, 4, 3, 2)$, $b = (1, 2, 0, 5, 4, 5)$ — certified `IsEulerian`
  and exact $\operatorname{rt} = 14$.
- **Binary Eulerian $n = 7$ Martyugin witness:**
  `martyugin7Witness`: $a = (0, 2, 1, 0, 4, 6, 5)$, $b = (1, 3, 4, 5, 2, 3, 6)$ — certified
  `IsEulerian` and exact $\operatorname{rt} = 22$.
- **Binary sink witnesses:**
  - `sink5Witness` ($n = 5$): certified sink state `0` and exact $\operatorname{rt} = 9 < 10$
    (matching the class-wide binary sink maximum proved in `Sink5Bound.lean`).
  - `sink6Witness` ($n = 6$): certified single automaton with sink state `0` and exact
    $\operatorname{rt} = 13 < 15$ (no class-wide $n = 6$ binary sink maximum is proved in Lean).
-/

@[expose] public section

namespace CernyAutomata

/-! ### Verified Bitmask Distance-Potential Engine -/

/-- Decode a `Nat` bitmask `m` into a `Finset (Fin n)`. -/
def maskToFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => m.testBit i.val)

/-- Full bitmask `2^n - 1` on `Fin n`. -/
def fullMask (n : ℕ) : ℕ :=
  2 ^ n - 1

/-- Forward image of bitmask `m` under a single letter `a` in `A : DFA (Fin n) α`. -/
def stepMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (m : ℕ) (a : α) : ℕ :=
  (List.finRange n).foldl
    (fun acc i => if m.testBit i.val then acc ||| (1 <<< (A.δ i a).val) else acc) 0

/-- Forward bitmask evaluation of a word `w` starting from `fullMask n`. -/
def evalMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) : ℕ :=
  w.foldl (stepMask A) (fullMask n)

private lemma testBit_one_shiftLeft (k j : ℕ) :
    (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hkj : k = j
  · subst hkj
    simp
  · by_cases hge : j ≥ k
    · have hsub : j - k ≠ 0 := by omega
      have h0 : (1 : ℕ).testBit (j - k) = false := by
        cases h : j - k with
        | zero => exact absurd h hsub
        | succ m => simp [Nat.testBit_succ]
      simp [hkj, hge, h0]
    · simp [hkj, hge]

lemma testBit_foldl_or {n : ℕ} (P : Fin n → Bool) (f : Fin n → Fin n)
    (l : List (Fin n)) (acc : ℕ) (j : ℕ) :
    (l.foldl (fun a i => if P i then a ||| (1 <<< (f i).val) else a) acc).testBit j =
      (acc.testBit j || l.any (fun i => P i && decide ((f i).val = j))) := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hP : P x = true
    · simp only [hP, ↓reduceIte, Bool.true_and]
      rw [Nat.testBit_or, testBit_one_shiftLeft, Bool.or_assoc]
    · simp only [hP, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_or]

lemma maskToFinset_fullMask (n : ℕ) :
    maskToFinset n (fullMask n) = Finset.univ := by
  ext j
  unfold maskToFinset
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, iff_true]
  unfold fullMask
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true j.isLt

lemma maskToFinset_stepMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (m : ℕ) (a : α) :
    maskToFinset n (stepMask A m a) = imgSet A [a] (maskToFinset n m) := by
  ext j
  unfold maskToFinset
  rw [Finset.mem_filter, mem_imgSet]
  simp only [Finset.mem_univ, true_and, Finset.mem_filter, evalWord_singleton]
  unfold stepMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, hi, heq⟩
    exact ⟨i, hi, Fin.ext heq⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, List.mem_finRange i, hi, rfl⟩

lemma stepMask_lt_two_pow {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (m : ℕ) (a : α) :
    stepMask A m a < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  unfold stepMask
  rw [testBit_foldl_or]
  simp only [Nat.zero_testBit, Bool.false_or]
  cases h : (List.finRange n).any (fun i => m.testBit i.val && decide ((A.δ i a).val = j)) with
  | false => rfl
  | true =>
    exfalso
    rw [List.any_eq_true] at h
    rcases h with ⟨i, _, hi⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    have := (A.δ i a).isLt
    omega

lemma evalMask_lt_two_pow {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) :
    evalMask A w < 2 ^ n := by
  refine List.reverseRecOn w ?_ ?_
  · unfold evalMask fullMask
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
    simp only [List.foldl_nil]
    omega
  · intro u a _
    unfold evalMask
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact stepMask_lt_two_pow A _ a

lemma maskToFinset_evalMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) :
    maskToFinset n (evalMask A w) = imgSet A w Finset.univ := by
  refine List.reverseRecOn w ?_ ?_
  · unfold evalMask
    simp only [List.foldl_nil, imgSet_nil]
    exact maskToFinset_fullMask n
  · intro u a ih
    unfold evalMask at ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, maskToFinset_stepMask, ih, imgSet_append]

lemma eq_one_shiftLeft_of_maskToFinset_singleton {n m : ℕ} (hm : m < 2 ^ n) {q : Fin n}
    (h : maskToFinset n m = {q}) : m = 1 <<< q.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_one_shiftLeft]
  by_cases hjn : j < n
  · have hmem : (⟨j, hjn⟩ : Fin n) ∈ maskToFinset n m ↔ (⟨j, hjn⟩ : Fin n) = q := by
      rw [h, Finset.mem_singleton]
    unfold maskToFinset at hmem
    rw [Finset.mem_filter] at hmem
    simp only [Finset.mem_univ, true_and] at hmem
    by_cases hqj : q.val = j
    · have hfeq : (⟨j, hjn⟩ : Fin n) = q := Fin.ext hqj.symm
      rw [decide_eq_true hqj]
      exact hmem.mpr hfeq
    · have hfne : (⟨j, hjn⟩ : Fin n) ≠ q := fun heq => hqj (congrArg Fin.val heq).symm
      rw [decide_eq_false hqj]
      cases htb : m.testBit j with
      | false => rfl
      | true => exact absurd (hmem.mp htb) hfne
  · have hqj : q.val ≠ j := by have := q.isLt; omega
    rw [decide_eq_false hqj]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))

/-- Fast bounded check `∀ m < bound, P m` split in chunks of 32 so kernel recursion stays shallow. -/
def allRangeChunked (bound : ℕ) (P : ℕ → Bool) : Bool :=
  (List.range ((bound + 31) / 32)).all fun blk =>
    (List.range 32).all fun off =>
      let m := 32 * blk + off
      if m < bound then P m else true

lemma allRangeChunked_sound (bound : ℕ) (P : ℕ → Bool)
    (h : allRangeChunked bound P = true) : ∀ m : ℕ, m < bound → P m = true := by
  intro m hm
  unfold allRangeChunked at h
  simp only [List.all_eq_true, List.mem_range] at h
  have hblk : m / 32 < (bound + 31) / 32 := by omega
  have hoff : m % 32 < 32 := Nat.mod_lt m (by omega)
  have hres := h (m / 32) hblk (m % 32) hoff
  have hdiv : 32 * (m / 32) + m % 32 = m := Nat.div_add_mod m 32
  simp only [hdiv, hm, ↓reduceIte] at hres
  exact hres

/-- Check that a distance function `dist : ℕ → ℕ` is a valid 1-Lipschitz potential for `A`. -/
def checkDistCert {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (letters : List α)
    (dist : ℕ → ℕ) : Bool :=
  decide (dist (fullMask n) = 0) &&
  allRangeChunked (2 ^ n) (fun m =>
    letters.all (fun a => decide (dist (stepMask A m a) ≤ dist m + 1)))

lemma evalMask_dist_le {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (letters : List α)
    (hletters : ∀ a : α, a ∈ letters) (dist : ℕ → ℕ)
    (hcert : checkDistCert A letters dist = true) (w : List α) :
    dist (evalMask A w) ≤ w.length := by
  unfold checkDistCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  obtain ⟨hinit, hchunk⟩ := hcert
  have hstep := allRangeChunked_sound (2 ^ n) _ hchunk
  refine List.reverseRecOn w ?_ ?_
  · unfold evalMask
    simp only [List.foldl_nil, List.length_nil]
    omega
  · intro u a ih
    have hu_lt : evalMask A u < 2 ^ n := evalMask_lt_two_pow A u
    have hlip_all := hstep (evalMask A u) hu_lt
    have hlip : dist (stepMask A (evalMask A u) a) ≤ dist (evalMask A u) + 1 := by
      have := List.all_eq_true.mp hlip_all a (hletters a)
      simpa using this
    unfold evalMask at hlip ih ⊢
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    omega

/-- Certified synchronization lower bound via 1-Lipschitz distance potential. -/
theorem sync_lower_of_distCert {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (letters : List α)
    (hletters : ∀ a : α, a ∈ letters) (dist : ℕ → ℕ) (k : ℕ)
    (hcert : checkDistCert A letters dist = true)
    (hsing : (List.finRange n).all (fun q => decide (k ≤ dist (1 <<< q.val))) = true) :
    ∀ w : List α, IsSyncWord A w → k ≤ w.length := by
  intro w hw
  unfold IsSyncWord at hw
  rw [Finset.card_eq_one] at hw
  obtain ⟨q, hq⟩ := hw
  have hmask : evalMask A w = 1 <<< q.val :=
    eq_one_shiftLeft_of_maskToFinset_singleton (evalMask_lt_two_pow A w)
      ((maskToFinset_evalMask A w).trans hq)
  have hqge : k ≤ dist (1 <<< q.val) := by
    have := List.all_eq_true.mp hsing q (List.mem_finRange q)
    simpa using this
  have hle := evalMask_dist_le A letters hletters dist hcert w
  rw [hmask] at hle
  exact le_trans hqge hle

/-- Certified avoiding-word lower bound via 1-Lipschitz distance potential. -/
theorem avoid_lower_of_distCert {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (letters : List α)
    (hletters : ∀ a : α, a ∈ letters) (dist : ℕ → ℕ) (q : Fin n) (k : ℕ)
    (hcert : checkDistCert A letters dist = true)
    (havoid : allRangeChunked (2 ^ n) (fun m => m.testBit q.val || decide (k ≤ dist m)) = true) :
    ∀ w : List α, IsAvoidWord A q w → k ≤ w.length := by
  intro w hw
  have hnot_bit : (evalMask A w).testBit q.val = false := by
    cases htb : (evalMask A w).testBit q.val with
    | false => rfl
    | true =>
      exfalso
      apply hw
      rw [← maskToFinset_evalMask A w]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, htb⟩
  have hge : k ≤ dist (evalMask A w) := by
    have h := allRangeChunked_sound (2 ^ n) _ havoid (evalMask A w) (evalMask_lt_two_pow A w)
    simp only [hnot_bit, Bool.false_or, decide_eq_true_eq] at h
    exact h
  exact le_trans hge (evalMask_dist_le A letters hletters dist hcert w)

/-- Certified synchronization upper bound via `evalMask`: if `evalMask A w = 1 <<< t.val`, then `IsSyncWord A w`. -/
theorem isSyncWord_of_evalMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) (t : Fin n)
    (h : evalMask A w = 1 <<< t.val) : IsSyncWord A w := by
  unfold IsSyncWord
  rw [← maskToFinset_evalMask A w, h]
  have hsing : maskToFinset n (1 <<< t.val) = {t} := by
    ext j
    unfold maskToFinset
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, testBit_one_shiftLeft, decide_eq_true_eq]
    exact ⟨fun heq => Fin.ext heq.symm, fun heq => (congrArg Fin.val heq).symm⟩
  rw [hsing, Finset.card_singleton]

/-- Certified avoiding upper bound via `evalMask`: if `(evalMask A w).testBit q.val = false`, then `IsAvoidWord A q w`. -/
theorem isAvoidWord_of_evalMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (q : Fin n) (w : List α)
    (h : (evalMask A w).testBit q.val = false) : IsAvoidWord A q w := by
  unfold IsAvoidWord
  rw [← maskToFinset_evalMask A w]
  unfold maskToFinset
  rw [Finset.mem_filter]
  simp [h]

private lemma all_bool_mem (b : Bool) : b ∈ ([false, true] : List Bool) := by
  cases b <;> simp

private lemma all_fin3_mem (c : Fin 3) : c ∈ ([0, 1, 2] : List (Fin 3)) := by
  fin_cases c <;> simp

/-! ### Binary Eulerian $n = 4$ Witnesses (Refuting the Bound `4`) -/

def eul4Dist1 (m : ℕ) : ℕ :=
  (#[99, 6, 5, 99, 6, 3, 3, 99, 7, 4, 2, 99, 4, 1, 1, 0]).getD m 99

def eul4Dist2 (m : ℕ) : ℕ :=
  (#[99, 5, 6, 99, 7, 4, 3, 99, 8, 2, 4, 99, 5, 1, 1, 0]).getD m 99

theorem eul4Witness1_isEulerian : IsEulerian eul4Witness1 := by
  unfold IsEulerian; decide

/-- **Refutation of `Binary Eulerian Max rt(4) = 4`:**
    `eul4Witness1` is a binary Eulerian $4$-state DFA with exact reset threshold `5`
    (attained by `abaab`). -/
theorem eul4Witness1_exact_rt : HasExactResetThreshold eul4Witness1 5 := by
  constructor
  · exact ⟨[false, true, false, false, true], rfl,
      isSyncWord_of_evalMask eul4Witness1 _ ⟨1, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert eul4Witness1 [false, true] all_bool_mem eul4Dist1 5
      (by decide) (by decide)

theorem eul4Witness2_isEulerian : IsEulerian eul4Witness2 := by
  unfold IsEulerian; decide

/-- Second binary Eulerian $n = 4$ witness achieving exact $\operatorname{rt} = 5$
    via `aabaa`. -/
theorem eul4Witness2_exact_rt : HasExactResetThreshold eul4Witness2 5 := by
  constructor
  · exact ⟨[false, false, true, false, false], rfl,
      isSyncWord_of_evalMask eul4Witness2 _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert eul4Witness2 [false, true] all_bool_mem eul4Dist2 5
      (by decide) (by decide)

/-! ### Ternary $n = 3$ Avoiding Witness $\mathcal{T}_3^{\mathrm{av}}$ -/

def tern3Dist (m : ℕ) : ℕ :=
  (#[99, 3, 4, 1, 5, 2, 99, 0]).getD m 99

/-- **Ternary $n = 3$ Avoiding Witness:**
    $\mathcal{T}_3^{\mathrm{av}}$ has exact avoiding threshold $\operatorname{at}(\mathcal{T}_3^{\mathrm{av}}, 0) = 4 = 2n - 2$
    (attained by `abca`) and exact reset threshold $\operatorname{rt}(\mathcal{T}_3^{\mathrm{av}}) = 3$
    (attained by `abc`). -/
theorem tern3AvoidWitness_exact_at_and_rt :
    HasExactAvoidingThreshold tern3AvoidWitness 0 4 ∧
    HasExactResetThreshold tern3AvoidWitness 3 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨[0, 1, 2, 0], rfl, isAvoidWord_of_evalMask tern3AvoidWitness 0 _ (by decide)⟩
  · exact avoid_lower_of_distCert tern3AvoidWitness [0, 1, 2] all_fin3_mem tern3Dist 0 4
      (by decide) (by decide)
  · exact ⟨[0, 1, 2], rfl, isSyncWord_of_evalMask tern3AvoidWitness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert tern3AvoidWitness [0, 1, 2] all_fin3_mem tern3Dist 3
      (by decide) (by decide)

/-! ### Binary Eulerian $n = 6$ Witness & $n = 7$ Martyugin Witness -/

/-- Explicit shortest synchronizing word of length `14` for `eul6Witness`. -/
def eul6SyncWord : List Bool :=
  [false, false, true, false, false, true, false, true, false, false, false, true, true, false]

def eul6Dist (m : ℕ) : ℕ :=
  if m < 32 then
    (#[99, 17, 18, 10, 16, 9, 10, 7, 14, 10, 11, 8, 7, 5, 4, 2,
       15, 11, 12, 9, 13, 11, 10, 99, 8, 6, 5, 2, 99, 99, 99, 1]).getD m 99
  else
    (#[15, 8, 9, 6, 10, 5, 7, 3, 99, 99, 99, 99, 99, 99, 99, 99,
       9, 7, 7, 5, 6, 4, 3, 1, 99, 99, 99, 99, 99, 99, 99, 0]).getD (m - 32) 99

theorem eul6Witness_isEulerian : IsEulerian eul6Witness := by
  unfold IsEulerian; decide

/-- **Binary Eulerian $n = 6$ Witness:**
    `eul6Witness` is Eulerian and has exact reset threshold `14`. -/
theorem eul6Witness_exact_rt : HasExactResetThreshold eul6Witness 14 := by
  constructor
  · exact ⟨eul6SyncWord, rfl, isSyncWord_of_evalMask eul6Witness _ ⟨3, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert eul6Witness [false, true] all_bool_mem eul6Dist 14
      (by decide) (by decide)

/-- Explicit shortest synchronizing word of length `22` for `martyugin7Witness`. -/
def martyugin7SyncWord : List Bool :=
  [true, true, false, true, false, true, false, true, true, true, false,
   true, false, true, false, true, true, true, false, true, false, true]

def martyugin7Dist (m : ℕ) : ℕ :=
  if m < 64 then
    if m < 32 then
      (#[99, 23, 24, 16, 25, 15, 14, 10, 22, 99, 14, 99, 17, 99, 9, 99,
         26, 13, 16, 8, 17, 7, 8, 5, 12, 99, 6, 99, 9, 99, 4, 99]).getD m 99
    else
      (#[23, 15, 21, 13, 13, 9, 11, 5, 15, 99, 99, 99, 7, 99, 99, 99,
         18, 10, 99, 99, 10, 7, 99, 3, 8, 99, 99, 99, 5, 99, 99, 99]).getD (m - 32) 99
  else
    if m < 96 then
      (#[24, 16, 14, 8, 20, 14, 10, 6, 14, 99, 8, 99, 12, 99, 4, 99,
         19, 9, 11, 6, 99, 99, 99, 4, 11, 99, 7, 99, 99, 99, 2, 99]).getD (m - 64) 99
    else
      (#[15, 10, 13, 7, 12, 8, 99, 99, 9, 99, 99, 99, 6, 99, 99, 99,
         13, 6, 99, 3, 99, 4, 99, 1, 5, 99, 99, 99, 2, 99, 1, 0]).getD (m - 96) 99

theorem martyugin7Witness_isEulerian : IsEulerian martyugin7Witness := by
  unfold IsEulerian; decide

/-- **Martyugin's Binary Eulerian $n = 7$ Witness:**
    exact reset threshold `22`. -/
theorem martyugin7Witness_exact_rt : HasExactResetThreshold martyugin7Witness 22 := by
  constructor
  · refine ⟨martyugin7SyncWord, rfl, ?_⟩
    rw [isSyncWord_iff_exists_unique_target]
    refine ⟨⟨3, by omega⟩, fun q => ?_⟩
    fin_cases q <;> rfl
  · exact sync_lower_of_distCert martyugin7Witness [false, true] all_bool_mem martyugin7Dist 22
      (by decide) (by decide)

/-! ### Binary Sink Alphabet-Drop Witnesses at $n = 5$ (`rt = 9 < 10`) & $n = 6$ (`rt = 13 < 15`) -/

def sink5Dist (m : ℕ) : ℕ :=
  (#[99, 9, 99, 8, 99, 7, 99, 99, 99, 6, 99, 4, 99, 5, 99, 99,
     99, 5, 99, 6, 99, 3, 99, 99, 99, 2, 99, 1, 99, 1, 99, 0]).getD m 99

def sink6Dist (m : ℕ) : ℕ :=
  if m < 32 then
    (#[99, 13, 99, 12, 99, 11, 99, 99, 99, 10, 99, 7, 99, 8, 99, 99,
       99, 8, 99, 9, 99, 8, 99, 99, 99, 5, 99, 7, 99, 5, 99, 99]).getD m 99
  else
    (#[99, 9, 99, 9, 99, 6, 99, 99, 99, 7, 99, 4, 99, 6, 99, 99,
       99, 6, 99, 6, 99, 3, 99, 99, 99, 2, 99, 1, 99, 1, 99, 0]).getD (m - 32) 99

/-- Binary sink $n = 5$ witness has sink `0` and exact $\operatorname{rt} = 9 < 10 = \frac{5 \cdot 4}{2}$. -/
theorem sink5Witness_sink_and_exact_rt :
    IsSinkState sink5Witness 0 ∧ HasExactResetThreshold sink5Witness 9 := by
  refine ⟨by intro a; cases a <;> rfl, ?_, ?_⟩
  · exact ⟨[false, false, true, false, false, false, true, false, false], rfl,
      isSyncWord_of_evalMask sink5Witness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert sink5Witness [false, true] all_bool_mem sink5Dist 9
      (by decide) (by decide)

/-- Binary sink $n = 6$ witness: single 6-state binary DFA with sink `0` and exact $\operatorname{rt} = 13 < 15 = \frac{6 \cdot 5}{2}$ (no class-wide $n = 6$ binary sink maximum is proved in Lean). -/
theorem sink6Witness_sink_and_exact_rt :
    IsSinkState sink6Witness 0 ∧ HasExactResetThreshold sink6Witness 13 := by
  refine ⟨by intro a; cases a <;> rfl, ?_, ?_⟩
  · exact ⟨[false, false, true, false, false, false, false, true, false, false, true, false, false],
      rfl, isSyncWord_of_evalMask sink6Witness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert sink6Witness [false, true] all_bool_mem sink6Dist 13
      (by decide) (by decide)

end CernyAutomata
