/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.ExtremalWitnesses

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Kari's 6-State Automaton: Pure-Kernel Corank-4 Threshold (`λ_4(K_6) = 17`) and Full Corank Profile

Pure-kernel (zero `native_decide`) bitmask cardinality and 1-Lipschitz BFS distance-potential
certification for Kari's 6-state sporadic extremal automaton `kari6DFA` (`K_6`, transitions
`a = (1, 2, 0, 4, 5, 3)` and `b = (0, 1, 5, 3, 2, 2)`):

- **`maskCard` and `maskCard_eq_card_maskToFinset`**: proves exact equality between the low-`n`
  bit popcount `maskCard n m` and `(maskToFinset n m).card`.
- **`rank_lower_of_distCert` and `card_imgSet_le_of_evalMask`**: lifts any 1-Lipschitz distance
  table `dist` satisfying `dist[2^n - 1] = 0`, `dist[stepMask A m a] ≤ dist[m] + 1`, and
  `dist[m] ≥ B` for every target mask `m` with popcount `≤ r` to a universal lower bound `≥ B`
  on all words reaching image cardinality `≤ r` (paired with an explicit length-`B` witness word
  to establish exactness).
- **`kari6_corank4_threshold_eq_17`**: proves semantically on `kari6DFA` that
  `HasExactRankThreshold kari6DFA 2 17` (i.e., `λ_4(K_6) = 17 > 16`: there exists a 17-letter
  word with image size `≤ 2`, and every word reaching image size `≤ 2` has length at least `17`).
- **`kari6_exact_rt`**: proves `HasExactResetThreshold kari6DFA 25`.
- **`kari6_corank_profile`**: certifies the full Kari `K_6` corank threshold sequence
  `(0, 1, 4, 9, 17, 25)` for image cardinalities `≤ 6, 5, 4, 3, 2, 1`.
-/

@[expose] public section

namespace CernyAutomata

/-- Popcount of the low `n` bits of bitmask `m`. -/
def maskCard : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, m => maskCard n m + if m.testBit n then 1 else 0

lemma maskCard_eq_sum_range (n m : ℕ) :
    maskCard n m = ∑ i ∈ Finset.range n, if m.testBit i then (1 : ℕ) else 0 := by
  induction n with
  | zero => simp [maskCard]
  | succ n ih =>
    simp only [maskCard, Finset.sum_range_succ, ih]

/-- Exact equality between bitmask popcount `maskCard n m` and `(maskToFinset n m).card`. -/
lemma maskCard_eq_card_maskToFinset (n m : ℕ) :
    maskCard n m = (maskToFinset n m).card := by
  rw [maskCard_eq_sum_range]
  have h1 : (∑ i : Fin n, if m.testBit i.val then (1 : ℕ) else 0) =
      ∑ i ∈ Finset.range n, if m.testBit i then (1 : ℕ) else 0 :=
    Fin.sum_univ_eq_sum_range (fun i => if m.testBit i then (1 : ℕ) else 0) n
  rw [← h1]
  unfold maskToFinset
  simp [Finset.sum_boole]

/-- Certified rank/corank upper bound via `evalMask`:
    if `maskCard n (evalMask A w) ≤ r`, then `(imgSet A w Finset.univ).card ≤ r`. -/
theorem card_imgSet_le_of_evalMask {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) (r : ℕ)
    (h : maskCard n (evalMask A w) ≤ r) : (imgSet A w Finset.univ).card ≤ r := by
  rw [← maskToFinset_evalMask A w, ← maskCard_eq_card_maskToFinset]
  exact h

/-- Certified rank/corank lower bound via 1-Lipschitz distance potential:
    if every bitmask `m < 2^n` with `maskCard n m ≤ r` has `k ≤ dist m`,
    then every word reaching image cardinality `≤ r` has length at least `k`. -/
theorem rank_lower_of_distCert {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (letters : List α)
    (hletters : ∀ a : α, a ∈ letters) (dist : ℕ → ℕ) (r k : ℕ)
    (hcert : checkDistCert A letters dist = true)
    (hrank : allRangeChunked (2 ^ n)
      (fun m => decide (r < maskCard n m) || decide (k ≤ dist m)) = true) :
    ∀ w : List α, (imgSet A w Finset.univ).card ≤ r → k ≤ w.length := by
  intro w hw
  have hcard : maskCard n (evalMask A w) ≤ r := by
    rw [maskCard_eq_card_maskToFinset, maskToFinset_evalMask]
    exact hw
  have hchk := allRangeChunked_sound (2 ^ n) _ hrank (evalMask A w) (evalMask_lt_two_pow A w)
  have hnot : decide (r < maskCard n (evalMask A w)) = false :=
    decide_eq_false (by omega)
  simp only [hnot, Bool.false_or, decide_eq_true_eq] at hchk
  exact le_trans hchk (evalMask_dist_le A letters hletters dist hcert w)

/-- Explicit 17-letter word reaching rank `2` (corank `4`) on Kari's 6-state automaton `K_6`. -/
def kari6Corank4Word : List Bool :=
  [true, false, false, true, false, true, false, true, false,
   false, true, true, false, true, false, false, true]

/-- Explicit 25-letter shortest synchronizing word for Kari's 6-state automaton `K_6`. -/
def kari6SyncWord : List Bool :=
  [true, false, false, true, false, true, false, true, false,
   false, true, true, false, true, false, false, true,
   false, false, true, false, true, false, false, true]

/-- Exact 1-Lipschitz subset-bitmask BFS distance table for Kari's 6-state automaton `K_6`. -/
def kari6Dist (m : ℕ) : ℕ :=
  if m < 32 then
    (#[99, 26, 27, 18, 25, 17, 19, 11, 27, 18, 19, 10, 21, 13, 13, 5,
       28, 22, 19, 14, 20, 14, 11, 6, 23, 17, 15, 11, 15, 9, 7, 2]).getD m 99
  else
    (#[26, 18, 20, 12, 17, 9, 12, 4, 22, 14, 14, 6, 16, 10, 8, 1,
       24, 16, 18, 10, 16, 8, 12, 3, 99, 99, 99, 99, 99, 99, 99, 0]).getD (m - 32) 99

private lemma kari6_all_bool_mem (b : Bool) : b ∈ ([false, true] : List Bool) := by
  cases b <;> simp

private lemma kari6_distCert : checkDistCert kari6DFA [false, true] kari6Dist = true := by
  decide

/-- **Kari's 6-State Automaton Corank-4 Threshold (`λ_4(K_6) = 17`):**
    There exists a 17-letter word sending `Fin 6` to a subset of cardinality `≤ 2` (corank `≥ 4`),
    and every word achieving image cardinality `≤ 2` has length at least `17`. -/
theorem kari6_corank4_threshold_eq_17 :
    HasExactRankThreshold kari6DFA 2 17 := by
  constructor
  · refine ⟨kari6Corank4Word, rfl, ?_⟩
    have hsub : imgSet kari6DFA kari6Corank4Word Finset.univ ⊆ ({0, 2} : Finset (Fin 6)) := by
      intro y hy
      obtain ⟨q, _, rfl⟩ := mem_imgSet.mp hy
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases q
      · right; rfl
      · right; rfl
      · left; rfl
      · left; rfl
      · right; rfl
      · right; rfl
    exact le_trans (Finset.card_le_card hsub) (Finset.card_pair (show (0 : Fin 6) ≠ 2 by decide)).le
  · exact rank_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 2 17
      kari6_distCert (by decide)

/-- **Kari's 6-State Automaton Exact Reset Threshold (`rt(K_6) = 25`):** -/
theorem kari6_exact_rt :
    HasExactResetThreshold kari6DFA 25 := by
  constructor
  · refine ⟨kari6SyncWord, rfl, ?_⟩
    rw [isSyncWord_iff_exists_unique_target]
    refine ⟨⟨2, by omega⟩, fun q => ?_⟩
    fin_cases q <;> rfl
  · exact sync_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 25
      kari6_distCert (by decide)

/-- **Full Kari `K_6` Corank Profile `(0, 1, 4, 9, 17, 25)`:**
    Exact shortest word lengths reaching image cardinality `≤ 6, 5, 4, 3, 2, 1`. -/
theorem kari6_corank_profile :
    HasExactRankThreshold kari6DFA 6 0 ∧
    HasExactRankThreshold kari6DFA 5 1 ∧
    HasExactRankThreshold kari6DFA 4 4 ∧
    HasExactRankThreshold kari6DFA 3 9 ∧
    HasExactRankThreshold kari6DFA 2 17 ∧
    HasExactRankThreshold kari6DFA 1 25 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, kari6_corank4_threshold_eq_17, ⟨?_, ?_⟩⟩
  · exact ⟨[], rfl, card_imgSet_le_of_evalMask kari6DFA [] 6 (by decide)⟩
  · intro _ _; exact Nat.zero_le _
  · exact ⟨[true], rfl, card_imgSet_le_of_evalMask kari6DFA [true] 5 (by decide)⟩
  · exact rank_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 5 1
      kari6_distCert (by decide)
  · exact ⟨[true, false, false, true], rfl,
      card_imgSet_le_of_evalMask kari6DFA [true, false, false, true] 4 (by decide)⟩
  · exact rank_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 4 4
      kari6_distCert (by decide)
  · exact ⟨[true, false, false, true, false, true, false, false, true], rfl,
      card_imgSet_le_of_evalMask kari6DFA
        [true, false, false, true, false, true, false, false, true] 3 (by decide)⟩
  · exact rank_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 3 9
      kari6_distCert (by decide)
  · obtain ⟨w, hlen, hsync⟩ := kari6_exact_rt.1
    exact ⟨w, hlen, hsync.le⟩
  · exact rank_lower_of_distCert kari6DFA [false, true] kari6_all_bool_mem kari6Dist 1 25
      kari6_distCert (by decide)

end CernyAutomata
