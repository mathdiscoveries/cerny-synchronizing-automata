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
import CernyAutomata.Sink5CertCore
import CernyAutomata.Sink5CertS0
import CernyAutomata.Sink5CertS1
import CernyAutomata.Sink5CertS2
import CernyAutomata.Sink5CertS3
import CernyAutomata.Sink5CertS4
import CernyAutomata.Sink5CertS5
import CernyAutomata.Sink5CertS6
import CernyAutomata.Sink5CertS7
import CernyAutomata.Sink5CertS8

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact Binary Sink Synchronizing Maxima for `n = 2, 3, 4, 5` (`max rt = 1, 3, 6, 9`)

Pure-kernel Lean 4 proofs of the exact universal binary sink synchronizing maxima across
`n ∈ {2, 3, 4, 5}`:

- **`n = 2, 3, 4` (`binary_sink2_max_reset_threshold_eq_1`,
  `binary_sink3_max_reset_threshold_eq_3`, `binary_sink4_max_reset_threshold_eq_6`):**
  The upper bounds `1, 3, 6` follow directly from Rystsov's general sink bound
  `rystsov_sink_reset_threshold_le` (`n(n - 1)/2`), and exactness is certified by explicit
  binary sink witnesses on `Fin 2`, `Fin 3`, and `Fin 4` via the pure-kernel 1-Lipschitz
  bitmask BFS verifier in `ExtremalWitnesses.lean`.
- **`n = 5` (`binary_sink5_reset_threshold_le_9`, `binary_sink5_max_reset_threshold_eq_9`):**
  Every synchronizing 5-state binary DFA with a sink state has reset threshold at most `9`,
  strictly below Rystsov's general-alphabet ceiling `5 · 4 / 2 = 10`, and `9` is attained by
  `sink5Witness`:
  1. **Case 1 (every state has shortest-path distance `≤ 3` to the sink):**
     Iterating `rystsov_sink_compress` three times shrinks `Finset.univ` (`|S| = 5`) to a
     subset containing the sink of size `≤ 2` in at most `1 + 2 + 3 = 6` letters; the
     remaining non-sink state (if any) reaches the sink in at most `3` letters, giving
     total length `≤ 9`.
  2. **Case 2 (some state has shortest-path distance `4` to the sink):**
     Ordering the five states along a shortest path of length `4` bijectively relabels the
     DFA by exact distance `0, 1, 2, 3, 4` to sink `0`. Every distance-`i` state (`i ≥ 1`)
     maps both letters into `{i - 1, ..., 4}` with at least one letter hitting `i - 1`,
     leaving exactly `9 × 7 × 5 × 3 = 945` canonical transition tables, each certified to
     admit a 9-letter reset word to `0` across 9 zero-Mathlib `decide +kernel` shards
     (`Sink5CertS0`–`Sink5CertS8`).
-/

section Sink5Bridge

namespace CernyAutomata

/-- Decode the low `k` bits of `w : ℕ` (LSB first) into a `List Bool` of length `k`. -/
private def decodeWord : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, w => (w % 2 == 1) :: decodeWord k (w / 2)

private lemma decodeWord_length : ∀ (k w : ℕ), (decodeWord k w).length = k
  | 0, _ => rfl
  | k + 1, w => by
    simp only [decodeWord, List.length_cons]
    rw [decodeWord_length k (w / 2)]

/-- Shortest-path distance from state `q` to sink `z` in `A : DFA (Fin 5) Bool`. -/
private noncomputable def distToSink (A : DFA (Fin 5) Bool) (z : Fin 5) (q : Fin 5) : ℕ :=
  open Classical in
  if h : ∃ l : ℕ, ∃ w : List Bool, w.length = l ∧ evalWord A q w = z then
    Nat.find h
  else 0

private lemma distToSink_spec (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5) :
    (∃ w : List Bool, w.length = distToSink A z q ∧ evalWord A q w = z) ∧
    (∀ w : List Bool, evalWord A q w = z → distToSink A z q ≤ w.length) := by
  classical
  have hex : ∃ l : ℕ, ∃ w : List Bool, w.length = l ∧ evalWord A q w = z := by
    obtain ⟨w, hw⟩ := sink_reachable_from_all A z hz hsync q
    exact ⟨w.length, w, rfl, hw⟩
  have heq : distToSink A z q = Nat.find hex := dite_eq_left hex
  rw [heq]
  refine ⟨Nat.find_spec hex, fun w hw => ?_⟩
  by_contra hlt
  exact Nat.find_min hex (by omega) ⟨w, rfl, hw⟩

private lemma distToSink_self (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) :
    distToSink A z z = 0 := by
  have hle := (distToSink_spec A z hz hsync z).2 [] rfl
  simp at hle
  omega

private lemma distToSink_eq_zero_iff (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5) :
    distToSink A z q = 0 ↔ q = z := by
  constructor
  · intro h0
    obtain ⟨w, hlen, hw⟩ := (distToSink_spec A z hz hsync q).1
    rw [h0] at hlen
    have hnil : w = [] := List.eq_nil_of_length_eq_zero hlen
    rw [hnil, evalWord_nil] at hw
    exact hw
  · rintro rfl
    exact distToSink_self A _ hz hsync

private lemma distToSink_le_succ_delta (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5) (c : Bool) :
    distToSink A z q ≤ distToSink A z (A.δ q c) + 1 := by
  obtain ⟨w, hlen, hw⟩ := (distToSink_spec A z hz hsync (A.δ q c)).1
  have hle := (distToSink_spec A z hz hsync q).2 (c :: w) (by simpa [evalWord_cons] using hw)
  simp only [List.length_cons] at hle
  omega

private lemma distToSink_exists_pred (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5)
    (hq : 1 ≤ distToSink A z q) :
    ∃ c : Bool, distToSink A z (A.δ q c) = distToSink A z q - 1 := by
  obtain ⟨w, hlen, hw⟩ := (distToSink_spec A z hz hsync q).1
  cases w with
  | nil =>
    simp at hlen
    omega
  | cons c u =>
    simp only [List.length_cons] at hlen
    simp only [evalWord_cons] at hw
    have hle := (distToSink_spec A z hz hsync (A.δ q c)).2 u hw
    have hge := distToSink_le_succ_delta A z hz hsync q c
    exact ⟨c, by omega⟩

private lemma distToSink_take (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5)
    {w : List Bool} (hlen : w.length = distToSink A z q) (hw : evalWord A q w = z)
    (i : ℕ) (hi : i ≤ distToSink A z q) :
    distToSink A z (evalWord A q (w.take i)) = distToSink A z q - i := by
  have hreach : evalWord A (evalWord A q (w.take i)) (w.drop i) = z := by
    rw [← evalWord_append, List.take_append_drop, hw]
  have hle := (distToSink_spec A z hz hsync (evalWord A q (w.take i))).2 (w.drop i) hreach
  rw [List.length_drop, hlen] at hle
  obtain ⟨u, hulen, hu⟩ := (distToSink_spec A z hz hsync (evalWord A q (w.take i))).1
  have hreach2 : evalWord A q (w.take i ++ u) = z := by
    rw [evalWord_append, hu]
  have hge := (distToSink_spec A z hz hsync q).2 (w.take i ++ u) hreach2
  rw [List.length_append, List.length_take, hlen, hulen] at hge
  omega

private lemma distToSink_le_four (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) (q : Fin 5) :
    distToSink A z q ≤ 4 := by
  obtain ⟨w, hlen, hw⟩ := (distToSink_spec A z hz hsync q).1
  let f : Fin (distToSink A z q + 1) → Fin 5 := fun i => evalWord A q (w.take i.val)
  have hfinj : Function.Injective f := by
    intro i j hij
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hi : distToSink A z (f i) = distToSink A z q - i.val :=
      distToSink_take A z hz hsync q hlen hw i.val (by omega)
    have hj : distToSink A z (f j) = distToSink A z q - j.val :=
      distToSink_take A z hz hsync q hlen hw j.val (by omega)
    rw [hij] at hi
    apply Fin.ext
    omega
  have hcard : (Finset.univ.image f).card ≤ (Finset.univ : Finset (Fin 5)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-! ### Case 1: Every State Has Distance `≤ 3` to the Sink (`1 + 2 + 3 + 3 = 9`) -/

private lemma sink5_compress_card2 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hle3 : ∀ q : Fin 5, distToSink A z q ≤ 3)
    (S : Finset (Fin 5)) (hzS : z ∈ S) (hcard : S.card ≤ 2) :
    ∃ w : List Bool, w.length ≤ 3 ∧ (imgSet A w S).card = 1 := by
  by_cases hS1 : S.card ≤ 1
  · refine ⟨[], by simp, ?_⟩
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨z, hzS⟩
    rw [imgSet_nil]
    omega
  · have hS2 : S.card = 2 := by omega
    have hnon : (S.erase z).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hzS]
      omega
    obtain ⟨p, hp⟩ := hnon
    obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
    have hS_sub : ∀ x ∈ S, x = z ∨ x = p := by
      have hpair_sub : ({z, p} : Finset (Fin 5)) ⊆ S := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hzS
        · exact hpS
      have hpair_card : ({z, p} : Finset (Fin 5)).card = 2 :=
        Finset.card_pair hpne.symm
      have hSeq : ({z, p} : Finset (Fin 5)) = S :=
        Finset.eq_of_subset_of_card_le hpair_sub (by omega)
      intro x hx
      rw [← hSeq] at hx
      simpa [Finset.mem_insert, Finset.mem_singleton] using hx
    obtain ⟨u, hulen, hpu⟩ := (distToSink_spec A z hz hsync p).1
    have hule3 : u.length ≤ 3 := by have := hle3 p; omega
    have himg : imgSet A u S = {z} := by
      ext y
      simp only [mem_imgSet, Finset.mem_singleton]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        rcases hS_sub x hxS with rfl | rfl
        · exact evalWord_sink hz u
        · exact hpu
      · intro hy
        rw [hy]
        exact ⟨z, hzS, evalWord_sink hz u⟩
    exact ⟨u, hule3, by rw [himg, Finset.card_singleton]⟩

private lemma sink5_compress_card3 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hle3 : ∀ q : Fin 5, distToSink A z q ≤ 3)
    (S : Finset (Fin 5)) (hzS : z ∈ S) (hcard : S.card ≤ 3) :
    ∃ w : List Bool, w.length ≤ 6 ∧ (imgSet A w S).card = 1 := by
  by_cases h2 : S.card ≤ 2
  · obtain ⟨w, hlen, hsync'⟩ := sink5_compress_card2 A z hz hsync hle3 S hzS h2
    exact ⟨w, by omega, hsync'⟩
  · have h3 : S.card = 3 := by omega
    obtain ⟨u, hulen, hzu, hucard⟩ := rystsov_sink_compress A z hz hsync S hzS (by omega)
    rw [Fintype.card_fin] at hulen
    obtain ⟨v, hvlen, hvsync⟩ :=
      sink5_compress_card2 A z hz hsync hle3 (imgSet A u S) hzu (by omega)
    exact ⟨u ++ v, by rw [List.length_append]; omega, by rw [imgSet_append]; exact hvsync⟩

private lemma sink5_compress_card4 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hle3 : ∀ q : Fin 5, distToSink A z q ≤ 3)
    (S : Finset (Fin 5)) (hzS : z ∈ S) (hcard : S.card ≤ 4) :
    ∃ w : List Bool, w.length ≤ 8 ∧ (imgSet A w S).card = 1 := by
  by_cases h3 : S.card ≤ 3
  · obtain ⟨w, hlen, hsync'⟩ := sink5_compress_card3 A z hz hsync hle3 S hzS h3
    exact ⟨w, by omega, hsync'⟩
  · have h4 : S.card = 4 := by omega
    obtain ⟨u, hulen, hzu, hucard⟩ := rystsov_sink_compress A z hz hsync S hzS (by omega)
    rw [Fintype.card_fin] at hulen
    obtain ⟨v, hvlen, hvsync⟩ :=
      sink5_compress_card3 A z hz hsync hle3 (imgSet A u S) hzu (by omega)
    exact ⟨u ++ v, by rw [List.length_append]; omega, by rw [imgSet_append]; exact hvsync⟩

private lemma sink5_case_dist_le_3 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hle3 : ∀ q : Fin 5, distToSink A z q ≤ 3) :
    HasResetThresholdAtMost A 9 := by
  have huniv : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
  obtain ⟨u, hulen, hzu, hucard⟩ :=
    rystsov_sink_compress A z hz hsync Finset.univ (Finset.mem_univ z) (by omega)
  rw [Fintype.card_fin] at hulen
  obtain ⟨v, hvlen, hvsync⟩ :=
    sink5_compress_card4 A z hz hsync hle3 (imgSet A u Finset.univ) hzu (by omega)
  exact ⟨u ++ v, by rw [List.length_append]; omega,
    by unfold IsSyncWord; rw [imgSet_append]; exact hvsync⟩

/-! ### Case 2: Canonical Distance-Ordered Reduction to All 945 Certified Tables -/

private lemma mem_opts1 {a b : ℕ} (ha : a < 5) (hb : b < 5) (h : a = 0 ∨ b = 0) :
    (a, b) ∈ Sink5Cert.opts1 := by
  unfold Sink5Cert.opts1
  rcases h with rfl | rfl
  · interval_cases b <;> simp
  · interval_cases a <;> simp

private lemma mem_opts2 {a b : ℕ} (ha1 : 1 ≤ a) (ha : a < 5)
    (hb1 : 1 ≤ b) (hb : b < 5) (h : a = 1 ∨ b = 1) :
    (a, b) ∈ Sink5Cert.opts2 := by
  unfold Sink5Cert.opts2
  rcases h with rfl | rfl
  · interval_cases b <;> simp
  · interval_cases a <;> simp

private lemma mem_opts3 {a b : ℕ} (ha1 : 2 ≤ a) (ha : a < 5)
    (hb1 : 2 ≤ b) (hb : b < 5) (h : a = 2 ∨ b = 2) :
    (a, b) ∈ Sink5Cert.opts3 := by
  unfold Sink5Cert.opts3
  rcases h with rfl | rfl
  · interval_cases b <;> simp
  · interval_cases a <;> simp

private lemma mem_opts4 {a b : ℕ} (ha1 : 3 ≤ a) (ha : a < 5)
    (hb1 : 3 ≤ b) (hb : b < 5) (h : a = 3 ∨ b = 3) :
    (a, b) ∈ Sink5Cert.opts4 := by
  unfold Sink5Cert.opts4
  rcases h with rfl | rfl
  · interval_cases b <;> simp
  · interval_cases a <;> simp

private lemma mem_opts34 {p3 p4 : ℕ × ℕ}
    (h3 : p3 ∈ Sink5Cert.opts3) (h4 : p4 ∈ Sink5Cert.opts4) :
    (p3, p4) ∈ Sink5Cert.opts34 := by
  simp [Sink5Cert.opts3] at h3
  simp [Sink5Cert.opts4] at h4
  rcases h3 with rfl | rfl | rfl | rfl | rfl <;>
    rcases h4 with rfl | rfl | rfl <;>
    decide

private lemma all_sink5_covered (p1 p2 p3 p4 : ℕ × ℕ)
    (h1 : p1 ∈ Sink5Cert.opts1) (h2 : p2 ∈ Sink5Cert.opts2)
    (h3 : p3 ∈ Sink5Cert.opts3) (h4 : p4 ∈ Sink5Cert.opts4) :
    ∃ w : ℕ, Sink5Cert.checkOne p1 p2 p3 p4 w = true := by
  have h34 := mem_opts34 h3 h4
  simp [Sink5Cert.opts1] at h1
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Sink5Cert.sink5_shard_0 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_1 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_2 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_3 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_4 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_5 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_6 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_7 p2 h2 p3 p4 h34
  · exact Sink5Cert.sink5_shard_8 p2 h2 p3 p4 h34

private lemma step5_eq_delta_val (B : DFA (Fin 5) Bool) (hB0 : ∀ c : Bool, B.δ 0 c = 0)
    (q : Fin 5) (c : Bool) :
    Sink5Cert.step5
      ((B.δ 1 false).val, (B.δ 1 true).val)
      ((B.δ 2 false).val, (B.δ 2 true).val)
      ((B.δ 3 false).val, (B.δ 3 true).val)
      ((B.δ 4 false).val, (B.δ 4 true).val)
      q.val c = (B.δ q c).val := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [hB0 c]
    rfl
  · fin_cases q
    · exact absurd rfl hq0
    · cases c <;> rfl
    · cases c <;> rfl
    · cases c <;> rfl
    · cases c <;> rfl

private lemma run5_eq_evalWord_val (B : DFA (Fin 5) Bool) (hB0 : ∀ c : Bool, B.δ 0 c = 0) :
    ∀ (k w : ℕ) (q : Fin 5),
      Sink5Cert.run5
        ((B.δ 1 false).val, (B.δ 1 true).val)
        ((B.δ 2 false).val, (B.δ 2 true).val)
        ((B.δ 3 false).val, (B.δ 3 true).val)
        ((B.δ 4 false).val, (B.δ 4 true).val)
        w k q.val = (evalWord B q (decodeWord k w)).val
  | 0, _, _ => rfl
  | k + 1, w, q => by
    simp only [Sink5Cert.run5, decodeWord, evalWord_cons]
    rw [step5_eq_delta_val B hB0 q (w % 2 == 1)]
    exact run5_eq_evalWord_val B hB0 k (w / 2) (B.δ q (w % 2 == 1))

private lemma decodeWord_sync_of_checkOne (B : DFA (Fin 5) Bool) (hB0 : ∀ c : Bool, B.δ 0 c = 0)
    {w : ℕ}
    (hchk : Sink5Cert.checkOne
      ((B.δ 1 false).val, (B.δ 1 true).val)
      ((B.δ 2 false).val, (B.δ 2 true).val)
      ((B.δ 3 false).val, (B.δ 3 true).val)
      ((B.δ 4 false).val, (B.δ 4 true).val) w = true) :
    ∀ q : Fin 5, evalWord B q (decodeWord 9 w) = 0 := by
  unfold Sink5Cert.checkOne at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨h0, h1, h2, h3, h4⟩ := hchk
  intro q
  apply Fin.ext
  rw [← run5_eq_evalWord_val B hB0 9 w q]
  fin_cases q
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma evalWord_conj {Q R α : Type*} (A : DFA Q α) (e : R → Q) (inv : Q → R)
    (hright : ∀ q : Q, e (inv q) = q)
    (B : DFA R α) (hB : ∀ r a, B.δ r a = inv (A.δ (e r) a)) :
    ∀ (w : List α) (r : R), e (evalWord B r w) = evalWord A (e r) w
  | [], _ => rfl
  | a :: w, r => by
    simp only [evalWord_cons]
    rw [evalWord_conj A e inv hright B hB w (B.δ r a), hB r a, hright]

private lemma sink5_case_dist_eq_4 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (q₄ : Fin 5) (hq4 : distToSink A z q₄ = 4) :
    HasResetThresholdAtMost A 9 := by
  have : Nonempty (Fin 5) := ⟨0⟩
  obtain ⟨w₄, hw4len, hw4⟩ := (distToSink_spec A z hz hsync q₄).1
  let e : Fin 5 → Fin 5 := fun i => evalWord A q₄ (w₄.take (4 - i.val))
  let inv : Fin 5 → Fin 5 :=
    fun q => ⟨distToSink A z q, by have := distToSink_le_four A z hz hsync q; omega⟩
  have he_dist : ∀ i : Fin 5, distToSink A z (e i) = i.val := by
    intro i
    have hi := i.isLt
    have h : distToSink A z (e i) = distToSink A z q₄ - (4 - i.val) :=
      distToSink_take A z hz hsync q₄ hw4len hw4 (4 - i.val) (by omega)
    omega
  have hleft : ∀ i : Fin 5, inv (e i) = i := by
    intro i
    apply Fin.ext
    exact he_dist i
  have he_inj : Function.Injective e := by
    intro i j hij
    rw [← hleft i, ← hleft j, hij]
  have himg : Finset.univ.image e = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (le_of_eq (Finset.card_image_of_injective _ he_inj).symm)
  have hright : ∀ q : Fin 5, e (inv q) = q := by
    intro q
    have hq : q ∈ Finset.univ.image e := by rw [himg]; exact Finset.mem_univ q
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hleft i]
  have he0 : e 0 = z :=
    (distToSink_eq_zero_iff A z hz hsync (e 0)).mp (he_dist 0)
  let B : DFA (Fin 5) Bool := ⟨fun i c => inv (A.δ (e i) c)⟩
  have hB0 : ∀ c : Bool, B.δ 0 c = 0 := by
    intro c
    apply Fin.ext
    change distToSink A z (A.δ (e 0) c) = 0
    rw [he0, hz c]
    exact distToSink_self A z hz hsync
  have hstep_ge : ∀ (i : Fin 5) (c : Bool), i.val - 1 ≤ (B.δ i c).val := by
    intro i c
    change i.val - 1 ≤ distToSink A z (A.δ (e i) c)
    have htri := distToSink_le_succ_delta A z hz hsync (e i) c
    rw [he_dist i] at htri
    omega
  have hstep_eq : ∀ (i : Fin 5), 1 ≤ i.val →
      (B.δ i false).val = i.val - 1 ∨ (B.δ i true).val = i.val - 1 := by
    intro i hi
    have hpos : 1 ≤ distToSink A z (e i) := by rw [he_dist i]; exact hi
    obtain ⟨c, hc⟩ := distToSink_exists_pred A z hz hsync (e i) hpos
    rw [he_dist i] at hc
    cases c
    · left; exact hc
    · right; exact hc
  have h1 : ((B.δ 1 false).val, (B.δ 1 true).val) ∈ Sink5Cert.opts1 :=
    mem_opts1 (B.δ 1 false).isLt (B.δ 1 true).isLt (hstep_eq 1 (by decide))
  have h2 : ((B.δ 2 false).val, (B.δ 2 true).val) ∈ Sink5Cert.opts2 :=
    mem_opts2 (hstep_ge 2 false) (B.δ 2 false).isLt (hstep_ge 2 true) (B.δ 2 true).isLt
      (hstep_eq 2 (by decide))
  have h3 : ((B.δ 3 false).val, (B.δ 3 true).val) ∈ Sink5Cert.opts3 :=
    mem_opts3 (hstep_ge 3 false) (B.δ 3 false).isLt (hstep_ge 3 true) (B.δ 3 true).isLt
      (hstep_eq 3 (by decide))
  have h4 : ((B.δ 4 false).val, (B.δ 4 true).val) ∈ Sink5Cert.opts4 :=
    mem_opts4 (hstep_ge 4 false) (B.δ 4 false).isLt (hstep_ge 4 true) (B.δ 4 true).isLt
      (hstep_eq 4 (by decide))
  obtain ⟨w, hchk⟩ := all_sink5_covered _ _ _ _ h1 h2 h3 h4
  have hBsync : ∀ i : Fin 5, evalWord B i (decodeWord 9 w) = 0 :=
    decodeWord_sync_of_checkOne B hB0 hchk
  refine ⟨decodeWord 9 w, (decodeWord_length 9 w).le, ?_⟩
  rw [isSyncWord_iff_exists_unique_target]
  refine ⟨z, fun q => ?_⟩
  calc evalWord A q (decodeWord 9 w)
      = evalWord A (e (inv q)) (decodeWord 9 w) := by rw [hright q]
    _ = e (evalWord B (inv q) (decodeWord 9 w)) :=
        (evalWord_conj A e inv hright B (fun _ _ => rfl) (decodeWord 9 w) (inv q)).symm
    _ = e 0 := by rw [hBsync (inv q)]
    _ = z := he0

/-! ### Exact Small Binary Sink Witnesses for `n = 2, 3, 4` (`rt = 1, 3, 6`) -/

private def sink2Witness : DFA (Fin 2) Bool where
  δ q c :=
    match c, q.val with
    | false, _ => 0
    | true, 0 => 0
    | true, _ => 1

private def sink3Witness : DFA (Fin 3) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 0
    | false, _ => 2
    | true, 0 => 0
    | true, 1 => 2
    | true, _ => 1

private def sink4Witness : DFA (Fin 4) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 0
    | false, 2 => 3
    | false, _ => 2
    | true, 0 => 0
    | true, 1 => 2
    | true, 2 => 3
    | true, _ => 1

private def sink2Dist (m : ℕ) : ℕ :=
  (#[99, 1, 99, 0]).getD m 99

private def sink3Dist (m : ℕ) : ℕ :=
  (#[99, 3, 99, 2, 99, 1, 99, 0]).getD m 99

private def sink4Dist (m : ℕ) : ℕ :=
  (#[99, 6, 99, 5, 99, 3, 99, 3, 99, 4, 99, 2, 99, 1, 99, 0]).getD m 99

private lemma sinkSmall_all_bool_mem (b : Bool) : b ∈ ([false, true] : List Bool) := by
  cases b <;> simp

private lemma sink2Witness_sink_and_exact_rt :
    IsSinkState sink2Witness 0 ∧ HasExactResetThreshold sink2Witness 1 := by
  refine ⟨by intro a; cases a <;> rfl, ?_, ?_⟩
  · exact ⟨[false], rfl, isSyncWord_of_evalMask sink2Witness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert sink2Witness [false, true] sinkSmall_all_bool_mem sink2Dist 1
      (by decide) (by decide)

private lemma sink3Witness_sink_and_exact_rt :
    IsSinkState sink3Witness 0 ∧ HasExactResetThreshold sink3Witness 3 := by
  refine ⟨by intro a; cases a <;> rfl, ?_, ?_⟩
  · exact ⟨[false, true, false], rfl,
      isSyncWord_of_evalMask sink3Witness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert sink3Witness [false, true] sinkSmall_all_bool_mem sink3Dist 3
      (by decide) (by decide)

private lemma sink4Witness_sink_and_exact_rt :
    IsSinkState sink4Witness 0 ∧ HasExactResetThreshold sink4Witness 6 := by
  refine ⟨by intro a; cases a <;> rfl, ?_, ?_⟩
  · exact ⟨[false, true, false, false, true, false], rfl,
      isSyncWord_of_evalMask sink4Witness _ ⟨0, by omega⟩ (by decide)⟩
  · exact sync_lower_of_distCert sink4Witness [false, true] sinkSmall_all_bool_mem sink4Dist 6
      (by decide) (by decide)

end CernyAutomata

end Sink5Bridge

@[expose] public section

namespace CernyAutomata

/-- **Exact 2-State Binary Sink Synchronizing Maximum (`max rt = 1`):**
    Every synchronizing 2-state binary sink DFA has reset threshold at most `1` (by Rystsov's
    bound `2 · 1 / 2 = 1`), and `a = (0, 0)`, `b = (0, 1)` attains exact reset threshold `1`. -/
theorem binary_sink2_max_reset_threshold_eq_1 :
    (∀ (A : DFA (Fin 2) Bool) (z : Fin 2),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 1) ∧
    (∃ (A : DFA (Fin 2) Bool) (z : Fin 2),
      IsSinkState A z ∧ HasExactResetThreshold A 1) := by
  refine ⟨fun A z hz hsync => ?_, ⟨sink2Witness, 0, sink2Witness_sink_and_exact_rt⟩⟩
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have h := rystsov_sink_reset_threshold_le A z hz hsync (by omega)
  rw [hcard, show 2 * (2 - 1) / 2 = 1 by decide] at h
  exact h

/-- **Exact 3-State Binary Sink Synchronizing Maximum (`max rt = 3`):**
    Every synchronizing 3-state binary sink DFA has reset threshold at most `3` (by Rystsov's
    bound `3 · 2 / 2 = 3`), and `a = (0, 0, 2)`, `b = (0, 2, 1)` attains exact reset threshold `3`. -/
theorem binary_sink3_max_reset_threshold_eq_3 :
    (∀ (A : DFA (Fin 3) Bool) (z : Fin 3),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 3) ∧
    (∃ (A : DFA (Fin 3) Bool) (z : Fin 3),
      IsSinkState A z ∧ HasExactResetThreshold A 3) := by
  refine ⟨fun A z hz hsync => ?_, ⟨sink3Witness, 0, sink3Witness_sink_and_exact_rt⟩⟩
  have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
  have h := rystsov_sink_reset_threshold_le A z hz hsync (by omega)
  rw [hcard, show 3 * (3 - 1) / 2 = 3 by decide] at h
  exact h

/-- **Exact 4-State Binary Sink Synchronizing Maximum (`max rt = 6`):**
    Every synchronizing 4-state binary sink DFA has reset threshold at most `6` (by Rystsov's
    bound `4 · 3 / 2 = 6`), and `a = (0, 0, 3, 2)`, `b = (0, 2, 3, 1)` attains exact reset threshold `6`. -/
theorem binary_sink4_max_reset_threshold_eq_6 :
    (∀ (A : DFA (Fin 4) Bool) (z : Fin 4),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 6) ∧
    (∃ (A : DFA (Fin 4) Bool) (z : Fin 4),
      IsSinkState A z ∧ HasExactResetThreshold A 6) := by
  refine ⟨fun A z hz hsync => ?_, ⟨sink4Witness, 0, sink4Witness_sink_and_exact_rt⟩⟩
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have h := rystsov_sink_reset_threshold_le A z hz hsync (by omega)
  rw [hcard, show 4 * (4 - 1) / 2 = 6 by decide] at h
  exact h

/-- **5-State Binary Sink Upper Bound (`rt(A) ≤ 9`):**
    Every synchronizing 5-state binary DFA `A` with a sink state `z` admits a reset word
    of length at most `9`, strictly below Rystsov's general-alphabet ceiling `10 = 5 · 4 / 2`. -/
theorem binary_sink5_reset_threshold_le_9 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A 9 := by
  by_cases h4 : ∃ q : Fin 5, distToSink A z q = 4
  · obtain ⟨q₄, hq4⟩ := h4
    exact sink5_case_dist_eq_4 A z hz hsync q₄ hq4
  · refine sink5_case_dist_le_3 A z hz hsync (fun q => ?_)
    have hle4 := distToSink_le_four A z hz hsync q
    have hne4 : distToSink A z q ≠ 4 := fun heq => h4 ⟨q, heq⟩
    omega

/-- **Exact 5-State Binary Sink Synchronizing Maximum (`max rt = 9`):**
    Every synchronizing 5-state binary sink DFA has reset threshold at most `9`, and
    `sink5Witness` attains exact reset threshold `9`. -/
theorem binary_sink5_max_reset_threshold_eq_9 :
    (∀ (A : DFA (Fin 5) Bool) (z : Fin 5),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 9) ∧
    (∃ (A : DFA (Fin 5) Bool) (z : Fin 5),
      IsSinkState A z ∧ HasExactResetThreshold A 9) :=
  ⟨binary_sink5_reset_threshold_le_9, ⟨sink5Witness, 0, sink5Witness_sink_and_exact_rt⟩⟩

end CernyAutomata
