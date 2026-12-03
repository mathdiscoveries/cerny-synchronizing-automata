/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic

import Mathlib.Tactic

/-!
# Deterministic Finite Automata, Synchronizing Words, Černý $\mathcal{C}_n$, Wielandt $\mathcal{W}_n$, and Rystsov's Sink Theorem

Foundational definitions and classical upper/lower bounds for the `CernyAutomata` library:

- **Complete DFAs (`DFA Q α`)**: word evaluation `evalWord`, forward subset action `imgSet`,
  preimage subset action `preimgSet`, synchronizing words (`IsSyncWord`, `HasResetThresholdAtMost`,
  `HasExactResetThreshold`), avoiding words (`IsAvoidWord`, `HasExactAvoidingThreshold`),
  compressing words (`IsCompWord`, with the pair-minimum characterization `isCompWord_iff_exists_pair`),
  extending words (`IsExtWord`), sink states (`IsSinkState`), and Eulerian DFAs (`IsEulerian`).
- **Classical extremal families**: Černý's automaton `CernyDFA n` ($n \ge 2$) with explicit reset
  word of length $(n - 1)^2$ (`cerny_upper_bound`), and Wielandt's automaton `WielandtDFA n`
  ($n \ge 3$) with explicit reset word $(a b^{n-2})^{n-2} a$ of length $n^2 - 3n + 3$
  (`wielandt_upper_bound`).
- **Rystsov's exact sink-state reset threshold (Rystsov 1997)**: proves unconditionally
  for every finite synchronizing DFA with a sink state that
  $\operatorname{rt}(\mathcal{A}) \le \frac{n(n - 1)}{2}$ (`rystsov_sink_reset_threshold_le`),
  and constructs Rystsov's $(n - 1)$-letter extremal witness `RystsovSinkDFA n` achieving exact
  $\operatorname{rt}(\mathcal{R}_n^{\mathrm{sink}}) = \frac{n(n - 1)}{2}$ via the $1$-Lipschitz
  subset-sum potential (`rystsovSinkDFA_exact_rt`).
-/

@[expose] public section

namespace CernyAutomata

@[simp]
lemma evalWord_nil {Q α : Type*} (A : DFA Q α) (q : Q) :
    evalWord A q [] = q := rfl

@[simp]
lemma evalWord_cons {Q α : Type*} (A : DFA Q α) (q : Q) (a : α) (w : List α) :
    evalWord A q (a :: w) = evalWord A (A.δ q a) w := rfl

@[simp]
lemma evalWord_singleton {Q α : Type*} (A : DFA Q α) (q : Q) (a : α) :
    evalWord A q [a] = A.δ q a := rfl

lemma evalWord_append {Q α : Type*} (A : DFA Q α) (q : Q) (u v : List α) :
    evalWord A q (u ++ v) = evalWord A (evalWord A q u) v := by
  simp [evalWord, List.foldl_append]

lemma mem_imgSet {Q α : Type*} [DecidableEq Q] {A : DFA Q α} {w : List α} {S : Finset Q} {y : Q} :
    y ∈ imgSet A w S ↔ ∃ x ∈ S, evalWord A x w = y := by
  simp [imgSet]

@[simp]
lemma imgSet_nil {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (S : Finset Q) :
    imgSet A [] S = S := by
  ext x
  simp [imgSet]

lemma imgSet_append {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (u v : List α) (S : Finset Q) :
    imgSet A (u ++ v) S = imgSet A v (imgSet A u S) := by
  ext y
  simp only [mem_imgSet, evalWord_append]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨evalWord A x u, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

lemma imgSet_cons {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (a : α) (w : List α) (S : Finset Q) :
    imgSet A (a :: w) S = imgSet A w (imgSet A [a] S) := by
  simpa using imgSet_append A [a] w S

lemma card_imgSet_le {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (w : List α) (S : Finset Q) :
    (imgSet A w S).card ≤ S.card :=
  Finset.card_image_le

lemma imgSet_mono {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (w : List α)
    {S T : Finset Q} (h : S ⊆ T) : imgSet A w S ⊆ imgSet A w T :=
  Finset.image_subset_image h

lemma mem_preimgSet {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} {w : List α} {S : Finset Q} {q : Q} :
    q ∈ preimgSet A w S ↔ evalWord A q w ∈ S := by
  simp [preimgSet]

@[simp]
lemma preimgSet_nil {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) :
    preimgSet A [] S = S := by
  ext q
  rw [mem_preimgSet, evalWord_nil]

lemma preimgSet_append {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (u v : List α) (S : Finset Q) :
    preimgSet A (u ++ v) S = preimgSet A u (preimgSet A v S) := by
  ext q
  simp [preimgSet, evalWord_append]

lemma preimgSet_cons {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (a : α) (w : List α) (S : Finset Q) :
    preimgSet A (a :: w) S = preimgSet A [a] (preimgSet A w S) := by
  simpa using preimgSet_append A [a] w S

lemma preimgSet_mono {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α)
    {S T : Finset Q} (h : S ⊆ T) : preimgSet A w S ⊆ preimgSet A w T := by
  intro q hq
  rw [mem_preimgSet] at hq ⊢
  exact h hq

lemma card_preimgSet_eq_card_of_bijective {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (w : List α) (S : Finset Q)
    (hbij : Function.Bijective (fun q => evalWord A q w)) :
    (preimgSet A w S).card = S.card := by
  refine Finset.card_bij (fun q _ => evalWord A q w) ?_ ?_ ?_
  · intro q hq
    exact (mem_preimgSet.mp hq)
  · intro q₁ _ q₂ _ h
    exact hbij.1 h
  · intro y hy
    obtain ⟨q, rfl⟩ := hbij.2 y
    exact ⟨q, mem_preimgSet.mpr hy, rfl⟩

lemma isSyncWord_iff_exists_unique_target {Q α : Type*} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : DFA Q α) (w : List α) :
    IsSyncWord A w ↔ ∃ t : Q, ∀ q : Q, evalWord A q w = t := by
  unfold IsSyncWord
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, fun q => ?_⟩
    have hmem : evalWord A q w ∈ ({t} : Finset Q) := by
      rw [← ht]
      exact mem_imgSet.mpr ⟨q, Finset.mem_univ q, rfl⟩
    exact Finset.mem_singleton.mp hmem
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    ext y
    simp only [mem_imgSet, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl⟩
      exact ht q
    · rintro rfl
      obtain ⟨q₀⟩ := ‹Nonempty Q›
      exact ⟨q₀, ht q₀⟩

/-- Pair-minimum characterization of subset compression:
    `|S · w| < |S|` iff `w` merges two distinct states of `S`. -/
lemma isCompWord_iff_exists_pair {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (S : Finset Q) (w : List α) :
    IsCompWord A S w ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ evalWord A x w = evalWord A y w := by
  unfold IsCompWord imgSet
  constructor
  · intro hlt
    by_contra h
    push Not at h
    have hinj : Set.InjOn (fun q => evalWord A q w) S := by
      intro x hx y hy hxy
      by_contra hne
      exact h x hx y hy hne hxy
    have hEq := Finset.card_image_of_injOn hinj
    omega
  · rintro ⟨x, hx, y, hy, hne, hEq⟩
    have hlt : (S.erase y).card < S.card := by
      have : (S.erase y).card + 1 = S.card := Finset.card_erase_add_one hy
      omega
    have hsub : S.image (fun q => evalWord A q w) ⊆ (S.erase y).image (fun q => evalWord A q w) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      by_cases hpy : p = y
      · subst hpy
        exact Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩, hEq⟩
      · exact Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hpy, hp⟩, rfl⟩
    exact lt_of_le_of_lt (le_trans (Finset.card_le_card hsub) Finset.card_image_le) hlt

lemma evalWord_sink {Q α : Type*} {A : DFA Q α} {z : Q} (hz : IsSinkState A z) (w : List α) :
    evalWord A z w = z := by
  induction w with
  | nil => rfl
  | cons a t ih => simp [evalWord_cons, hz a, ih]

/-! ### Classical Černý Automaton $\mathcal{C}_n$ ($n \ge 2$) -/

lemma cerny_eval_b_pow (n : ℕ) (hn : 2 ≤ n) (q : Fin n) (t : ℕ) :
    (evalWord (CernyDFA n hn) q (List.replicate t true)).val = (q.val + t) % n := by
  induction t generalizing q with
  | zero =>
    simp [evalWord, Nat.mod_eq_of_lt q.isLt]
  | succ t ih =>
    rw [List.replicate_succ, evalWord_cons, ih]
    simp only [CernyDFA]
    rw [Nat.mod_add_mod]
    congr 1
    omega

lemma cerny_eval_b_pred (n : ℕ) (hn : 2 ≤ n) (q : Fin n) :
    (evalWord (CernyDFA n hn) q (List.replicate (n - 1) true)).val =
      if q.val = 0 then n - 1 else q.val - 1 := by
  rw [cerny_eval_b_pow]
  by_cases hq : q.val = 0
  · simp [hq, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · have h1 : q.val + (n - 1) = n + (q.val - 1) := by omega
    have h2 : q.val - 1 < n := by omega
    simp [hq, h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]

/-- Repeating `b^{n-1} a` `r` times. -/
def cernyBlock (n : ℕ) : List Bool :=
  List.replicate (n - 1) true ++ [false]

/-- Černý's explicit synchronizing word `a (b^{n-1} a)^{n-2}` of length `(n - 1)^2`. -/
def cernySyncWord (n : ℕ) : List Bool :=
  false :: (List.replicate (n - 2) (cernyBlock n)).flatten

lemma cernyBlock_length (n : ℕ) (hn : 2 ≤ n) : (cernyBlock n).length = n := by
  simp [cernyBlock]
  omega

lemma cernySyncWord_length (n : ℕ) (hn : 2 ≤ n) :
    (cernySyncWord n).length = (n - 1) ^ 2 := by
  simp only [cernySyncWord, List.length_cons, List.length_flatten, List.map_replicate,
    List.sum_replicate, cernyBlock_length n hn, smul_eq_mul]
  have : (n - 2) * n + 1 = (n - 1) * (n - 1) := by
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega]
    ring
  rw [sq]
  exact this

lemma cerny_block_step (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk1 : 1 ≤ k) (_hkn : k ≤ n - 1)
    (q : Fin n) (hq1 : 1 ≤ q.val) (hqk : q.val ≤ k) :
    1 ≤ (evalWord (CernyDFA n hn) q (cernyBlock n)).val ∧
      (evalWord (CernyDFA n hn) q (cernyBlock n)).val ≤ max 1 (k - 1) := by
  unfold cernyBlock
  rw [evalWord_append, evalWord_singleton]
  set p := evalWord (CernyDFA n hn) q (List.replicate (n - 1) true)
  have hp : p.val = q.val - 1 := by
    have h := cerny_eval_b_pred n hn q
    have hq0 : q.val ≠ 0 := by omega
    simpa [p, hq0] using h
  simp only [CernyDFA]
  split_ifs with h0
  · dsimp; omega
  · omega

lemma cerny_blocks_iter (n : ℕ) (hn : 2 ≤ n) (r : ℕ) (hr : r ≤ n - 2) :
    ∀ q : Fin n, 1 ≤ q.val → q.val ≤ n - 1 →
      1 ≤ (evalWord (CernyDFA n hn) q ((List.replicate r (cernyBlock n)).flatten)).val ∧
      (evalWord (CernyDFA n hn) q ((List.replicate r (cernyBlock n)).flatten)).val ≤
        n - 1 - r := by
  induction r with
  | zero =>
    intro q h1 h2
    simp [h1, h2]
  | succ r ih =>
    intro q h1 h2
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, evalWord_append]
    obtain ⟨hm1, hm2⟩ := ih (by omega) q h1 h2
    have hstep := cerny_block_step n hn (n - 1 - r) (by omega) (by omega)
      (evalWord (CernyDFA n hn) q ((List.replicate r (cernyBlock n)).flatten)) hm1 hm2
    refine ⟨hstep.1, ?_⟩
    have : max 1 (n - 1 - r - 1) = n - 1 - (r + 1) := by omega
    omega

/-- Černý's explicit word `a (b^{n-1} a)^{n-2}` synchronizes $\mathcal{C}_n$ to state `1`. -/
theorem cernySyncWord_isSyncWord (n : ℕ) (hn : 2 ≤ n) :
    IsSyncWord (CernyDFA n hn) (cernySyncWord n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isSyncWord_iff_exists_unique_target]
  refine ⟨⟨1, by omega⟩, fun q => ?_⟩
  unfold cernySyncWord
  rw [evalWord_cons]
  have hq1 : 1 ≤ ((CernyDFA n hn).δ q false).val := by
    simp only [CernyDFA]
    split_ifs with h0
    · simp
    · omega
  have hq2 : ((CernyDFA n hn).δ q false).val ≤ n - 1 := by
    have := ((CernyDFA n hn).δ q false).isLt
    omega
  obtain ⟨hlo, hhi⟩ := cerny_blocks_iter n hn (n - 2) le_rfl ((CernyDFA n hn).δ q false) hq1 hq2
  apply Fin.ext
  dsimp
  omega

/-- Černý's classical upper bound: $\operatorname{rt}(\mathcal{C}_n) \le (n - 1)^2$ for all $n \ge 2$. -/
theorem cerny_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    HasResetThresholdAtMost (CernyDFA n hn) ((n - 1) ^ 2) :=
  ⟨cernySyncWord n, (cernySyncWord_length n hn).le, cernySyncWord_isSyncWord n hn⟩

/-! ### Classical Wielandt Automaton $\mathcal{W}_n$ ($n \ge 3$) -/

lemma wielandt_eval_b_pow (n : ℕ) (hn : 3 ≤ n) (q : Fin n) (t : ℕ) :
    (evalWord (WielandtDFA n hn) q (List.replicate t true)).val = (q.val + t) % n := by
  induction t generalizing q with
  | zero =>
    simp [evalWord, Nat.mod_eq_of_lt q.isLt]
  | succ t ih =>
    rw [List.replicate_succ, evalWord_cons, ih]
    simp only [WielandtDFA]
    rw [Nat.mod_add_mod]
    congr 1
    omega

/-- One cycle `b^{n-2} a` in Wielandt's canonical synchronizing word. -/
def wielandtBlock (n : ℕ) : List Bool :=
  List.replicate (n - 2) true ++ [false]

/-- Wielandt's explicit synchronizing word `a (b^{n-2} a)^{n-2}` of length `n^2 - 3n + 3`. -/
def wielandtSyncWord (n : ℕ) : List Bool :=
  false :: (List.replicate (n - 2) (wielandtBlock n)).flatten

lemma wielandtBlock_length (n : ℕ) (hn : 3 ≤ n) : (wielandtBlock n).length = n - 1 := by
  simp [wielandtBlock]
  omega

lemma wielandtSyncWord_length (n : ℕ) (hn : 3 ≤ n) :
    (wielandtSyncWord n).length = n ^ 2 - 3 * n + 3 := by
  simp only [wielandtSyncWord, List.length_cons, List.length_flatten, List.map_replicate,
    List.sum_replicate, wielandtBlock_length n hn, smul_eq_mul]
  have h1 : 3 * n ≤ n ^ 2 := by nlinarith
  zify [show 2 ≤ n by omega, show 1 ≤ n by omega, h1]
  ring

lemma wielandt_block_step (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk1 : 2 ≤ k) (_hkn : k ≤ n - 1)
    (q : Fin n) (hq1 : 1 ≤ q.val) (hqk : q.val ≤ k) :
    1 ≤ (evalWord (WielandtDFA n hn) q (wielandtBlock n)).val ∧
      (evalWord (WielandtDFA n hn) q (wielandtBlock n)).val ≤ k - 1 := by
  unfold wielandtBlock
  rw [evalWord_append, evalWord_singleton]
  set p := evalWord (WielandtDFA n hn) q (List.replicate (n - 2) true)
  have hp : p.val = (q.val + (n - 2)) % n := wielandt_eval_b_pow n hn q (n - 2)
  have hp_cases : (q.val = 1 ∧ p.val = n - 1) ∨ (2 ≤ q.val ∧ p.val = q.val - 2) := by
    by_cases h1 : q.val = 1
    · left
      refine ⟨h1, ?_⟩
      rw [hp, h1]
      have : 1 + (n - 2) = n - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]
    · right
      refine ⟨by omega, ?_⟩
      rw [hp]
      have : q.val + (n - 2) = n + (q.val - 2) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  simp only [WielandtDFA]
  rcases hp_cases with ⟨_, hpn⟩ | ⟨hq2, hpm⟩
  · have hnot : ¬ p.val + 1 < n := by omega
    simp [hnot]
    omega
  · have hlt : p.val + 1 < n := by omega
    simp [hlt]
    omega

lemma wielandt_blocks_iter (n : ℕ) (hn : 3 ≤ n) (r : ℕ) (hr : r ≤ n - 2) :
    ∀ q : Fin n, 1 ≤ q.val → q.val ≤ n - 1 →
      1 ≤ (evalWord (WielandtDFA n hn) q ((List.replicate r (wielandtBlock n)).flatten)).val ∧
      (evalWord (WielandtDFA n hn) q ((List.replicate r (wielandtBlock n)).flatten)).val ≤
        n - 1 - r := by
  induction r with
  | zero =>
    intro q h1 h2
    simp [h1, h2]
  | succ r ih =>
    intro q h1 h2
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, evalWord_append]
    obtain ⟨hm1, hm2⟩ := ih (by omega) q h1 h2
    have hstep := wielandt_block_step n hn (n - 1 - r) (by omega) (by omega)
      (evalWord (WielandtDFA n hn) q ((List.replicate r (wielandtBlock n)).flatten)) hm1 hm2
    refine ⟨hstep.1, ?_⟩
    omega

/-- Wielandt's canonical word `a (b^{n-2} a)^{n-2}` synchronizes $\mathcal{W}_n$ to state `1`. -/
theorem wielandtSyncWord_isSyncWord (n : ℕ) (hn : 3 ≤ n) :
    IsSyncWord (WielandtDFA n hn) (wielandtSyncWord n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [isSyncWord_iff_exists_unique_target]
  refine ⟨⟨1, by omega⟩, fun q => ?_⟩
  unfold wielandtSyncWord
  rw [evalWord_cons]
  have hq1 : 1 ≤ ((WielandtDFA n hn).δ q false).val := by
    simp only [WielandtDFA]
    split_ifs <;> simp
  have hq2 : ((WielandtDFA n hn).δ q false).val ≤ n - 1 := by
    have := ((WielandtDFA n hn).δ q false).isLt
    omega
  obtain ⟨hlo, hhi⟩ := wielandt_blocks_iter n hn (n - 2) le_rfl ((WielandtDFA n hn).δ q false) hq1 hq2
  apply Fin.ext
  dsimp
  omega

/-- Wielandt's reset-threshold upper bound: $\operatorname{rt}(\mathcal{W}_n) \le n^2 - 3n + 3$. -/
theorem wielandt_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    HasResetThresholdAtMost (WielandtDFA n hn) (n ^ 2 - 3 * n + 3) :=
  ⟨wielandtSyncWord n, (wielandtSyncWord_length n hn).le, wielandtSyncWord_isSyncWord n hn⟩

/-! ### Rystsov's Exact Sink-State Bound $\frac{n(n - 1)}{2}$ (Rystsov 1997) -/

/-- In a synchronizing DFA with sink state `z`, every state reaches `z`. -/
lemma sink_reachable_from_all {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (z : Q) (hz : IsSinkState A z) (hsync : IsSynchronizing A) :
    ∀ p : Q, ∃ u : List α, evalWord A p u = z := by
  have : Nonempty Q := ⟨z⟩
  obtain ⟨w, hw⟩ := hsync
  rw [isSyncWord_iff_exists_unique_target] at hw
  obtain ⟨t, ht⟩ := hw
  have htz : t = z := (ht z).symm.trans (evalWord_sink hz w)
  subst htz
  intro p
  exact ⟨w, ht p⟩

/-- One compression step for a sink DFA: any subset `S` containing sink `z` with `|S| ≥ 2`
    can be compressed in at most `|Q| - |S| + 1` steps while keeping `z`. -/
theorem rystsov_sink_compress {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (z : Q) (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (S : Finset Q) (hzS : z ∈ S) (hS2 : 2 ≤ S.card) :
    ∃ u : List α, u.length ≤ Fintype.card Q - S.card + 1 ∧
      z ∈ imgSet A u S ∧ (imgSet A u S).card < S.card := by
  -- There exists a shortest word mapping some `p ∈ S \ {z}` to `z`.
  have hex : ∃ ℓ : ℕ, ∃ p ∈ S, p ≠ z ∧ ∃ u : List α, u.length = ℓ ∧ evalWord A p u = z := by
    have hnon : (S.erase z).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hzS]
      omega
    obtain ⟨p, hp⟩ := hnon
    obtain ⟨hpne, hpS⟩ := Finset.mem_erase.mp hp
    obtain ⟨u, hu⟩ := sink_reachable_from_all A z hz hsync p
    exact ⟨u.length, p, hpS, hpne, u, rfl, hu⟩
  classical
  let ℓ := Nat.find hex
  have hℓ : ∃ p ∈ S, p ≠ z ∧ ∃ u : List α, u.length = ℓ ∧ evalWord A p u = z := Nat.find_spec hex
  have hmin : ∀ ℓ' < ℓ, ¬ (∃ p ∈ S, p ≠ z ∧ ∃ u : List α, u.length = ℓ' ∧ evalWord A p u = z) :=
    fun ℓ' hlt => Nat.find_min hex hlt
  obtain ⟨p, hpS, hpne, u, hulen, hpu⟩ := hℓ
  -- `ℓ ≥ 1` because `p ≠ z`
  have hℓpos : 1 ≤ ℓ := by
    by_contra h0
    have hℓ0 : ℓ = 0 := by omega
    rw [hℓ0] at hulen
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero hulen
    rw [hu0, evalWord_nil] at hpu
    exact hpne hpu
  -- The `ℓ - 1` strictly intermediate states `evalWord A p (u.take (i + 1))` for `i : Fin (ℓ - 1)`
  -- are pairwise distinct and all lie in `Finset.univ \ S`.
  let f : Fin (ℓ - 1) → Q := fun i => evalWord A p (u.take (i.val + 1))
  have hf_not_mem : ∀ i : Fin (ℓ - 1), f i ∉ S := by
    intro i hmem
    by_cases hfz : f i = z
    · -- `u.take (i + 1)` has length `i + 1 < ℓ` and maps `p ∈ S \ {z}` to `z`
      have hlt : i.val + 1 < ℓ := by omega
      have hlen : (u.take (i.val + 1)).length = i.val + 1 := by
        rw [List.length_take]; omega
      exact hmin (i.val + 1) hlt ⟨p, hpS, hpne, u.take (i.val + 1), hlen, hfz⟩
    · -- `u.drop (i + 1)` has length `ℓ - (i + 1) < ℓ` and maps `f i ∈ S \ {z}` to `z`
      have hlt : ℓ - (i.val + 1) < ℓ := by omega
      have hlen : (u.drop (i.val + 1)).length = ℓ - (i.val + 1) := by
        rw [List.length_drop, hulen]
      have hreach : evalWord A (f i) (u.drop (i.val + 1)) = z := by
        change evalWord A (evalWord A p (u.take (i.val + 1))) (u.drop (i.val + 1)) = z
        rw [← evalWord_append, List.take_append_drop, hpu]
      exact hmin (ℓ - (i.val + 1)) hlt ⟨f i, hmem, hfz, u.drop (i.val + 1), hlen, hreach⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
    suffices ∀ a b : Fin (ℓ - 1), a.val < b.val → f a = f b → False by
      rcases hlt_or with h | h
      · exact this i j h hij
      · exact this j i h hij.symm
    intro a b hab hfab
    let u' := u.take (a.val + 1) ++ u.drop (b.val + 1)
    have hu'len : u'.length = a.val + 1 + (ℓ - (b.val + 1)) := by
      simp [u', List.length_take, List.length_drop, hulen]
      omega
    have hu'lt : u'.length < ℓ := by omega
    have hu'eval : evalWord A p u' = z := by
      simp only [u', evalWord_append]
      change evalWord A (f a) (u.drop (b.val + 1)) = z
      rw [hfab]
      change evalWord A (evalWord A p (u.take (b.val + 1))) (u.drop (b.val + 1)) = z
      rw [← evalWord_append, List.take_append_drop, hpu]
    exact hmin u'.length hu'lt ⟨p, hpS, hpne, u', rfl, hu'eval⟩
  -- Count intermediate states inside `Finset.univ \ S`
  have hsub : Finset.univ.image f ⊆ Finset.univ \ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hf_not_mem i⟩
  have hcard_im : (Finset.univ.image f).card = ℓ - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  have hcard_sdiff : (Finset.univ \ S).card = Fintype.card Q - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hle_sdiff : ℓ - 1 ≤ Fintype.card Q - S.card := by
    rw [← hcard_im, ← hcard_sdiff]
    exact Finset.card_le_card hsub
  refine ⟨u, by omega, ?_, ?_⟩
  · exact mem_imgSet.mpr ⟨z, hzS, evalWord_sink hz u⟩
  · rw [← IsCompWord, isCompWord_iff_exists_pair]
    exact ⟨p, hpS, z, hzS, hpne, hpu.trans (evalWord_sink hz u).symm⟩

/-- Auxiliary descending induction for Rystsov's sink theorem. -/
private lemma rystsov_sink_iter {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (z : Q) (hz : IsSinkState A z) (hsync : IsSynchronizing A) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card Q → ∀ S : Finset Q, z ∈ S → S.card ≤ k →
      ∃ w : List α, w.length ≤ (k - 1) * (2 * Fintype.card Q - k) / 2 ∧
        (imgSet A w S).card = 1 := by
  intro k
  induction k with
  | zero => intro h0; omega
  | succ k ih =>
    intro _ hk_le S hzS hScard
    rw [Nat.add_sub_cancel]
    by_cases hS1 : S.card ≤ 1
    · refine ⟨[], by simp, ?_⟩
      have hpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨z, hzS⟩
      rw [imgSet_nil]
      omega
    · by_cases hSk : S.card ≤ k
      · obtain ⟨w, hwlen, hwsync⟩ := ih (by omega) (by omega) S hzS hSk
        refine ⟨w, le_trans hwlen ?_, hwsync⟩
        have hstep : (k - 1) * (2 * Fintype.card Q - k) + 2 * (Fintype.card Q - k) =
            k * (2 * Fintype.card Q - (k + 1)) := by
          have hk1 : 1 ≤ k := by omega
          zify [hk1, show k ≤ Fintype.card Q by omega,
            show k + 1 ≤ 2 * Fintype.card Q by omega,
            show k ≤ 2 * Fintype.card Q by omega]
          ring
        omega
      · have hSeq : S.card = k + 1 := by omega
        obtain ⟨u, hulen, hzu, hucard⟩ := rystsov_sink_compress A z hz hsync S hzS (by omega)
        obtain ⟨v, hvlen, hvsync⟩ := ih (by omega) (by omega) (imgSet A u S) hzu (by omega)
        refine ⟨u ++ v, ?_, ?_⟩
        · rw [List.length_append]
          have h1 : (k - 1) * (2 * Fintype.card Q - k) % 2 = 0 := by
            by_cases hkpar : k % 2 = 0
            · have : (2 * Fintype.card Q - k) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
            · have : (k - 1) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
          have h2 : k * (2 * Fintype.card Q - (k + 1)) % 2 = 0 := by
            by_cases hkpar : k % 2 = 0
            · rw [Nat.mul_mod, hkpar]; simp
            · have : (2 * Fintype.card Q - (k + 1)) % 2 = 0 := by omega
              rw [Nat.mul_mod, this]; simp
          have halg : (k - 1) * (2 * Fintype.card Q - k) + 2 * (Fintype.card Q - (k + 1) + 1) =
              k * (2 * Fintype.card Q - (k + 1)) := by
            have hk1 : 1 ≤ k := by omega
            zify [hk1, hk_le, show k + 1 ≤ 2 * Fintype.card Q by omega,
              show k ≤ 2 * Fintype.card Q by omega]
            ring
          omega
        · rw [imgSet_append]
          exact hvsync

/-- **Rystsov's Theorem (Rystsov 1997 upper bound):**
    Every synchronizing finite DFA on $n \ge 2$ states with a sink state has reset threshold
    at most $\frac{n(n - 1)}{2}$. -/
theorem rystsov_sink_reset_threshold_le {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (z : Q) (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hn : 2 ≤ Fintype.card Q) :
    HasResetThresholdAtMost A (Fintype.card Q * (Fintype.card Q - 1) / 2) := by
  obtain ⟨w, hwlen, hwsync⟩ :=
    rystsov_sink_iter A z hz hsync (Fintype.card Q) (by omega) le_rfl Finset.univ
      (Finset.mem_univ z) (by simp)
  refine ⟨w, ?_, hwsync⟩
  have hsub : 2 * Fintype.card Q - Fintype.card Q = Fintype.card Q := by omega
  rw [hsub, mul_comm] at hwlen
  exact hwlen

lemma rystsovSinkDFA_isSinkState_zero (n : ℕ) (hn : 2 ≤ n) :
    IsSinkState (RystsovSinkDFA n hn) ⟨0, by omega⟩ := by
  intro a
  simp only [RystsovSinkDFA]
  by_cases ha0 : a.val = 0
  · simp [ha0]
  · have hne : (0 : ℕ) ≠ a.val := Ne.symm ha0
    simp [ha0, hne]

/-- Every letter of $\mathcal{R}_n^{\mathrm{sink}}$ decreases the subset-sum potential
    $\Phi(S) = \sum_{x \in S} x$ by at most `1`. -/
lemma rystsovSinkDFA_potential_step (n : ℕ) (hn : 2 ≤ n)
    (a : Fin (n - 1)) (S : Finset (Fin n)) :
    ∑ x ∈ S, x.val ≤ (∑ x ∈ imgSet (RystsovSinkDFA n hn) [a] S, x.val) + 1 := by
  by_cases ha0 : a.val = 0
  · let p1 : Fin n := ⟨1, by omega⟩
    have hsub : S.erase p1 ⊆ imgSet (RystsovSinkDFA n hn) [a] S := by
      intro x hx
      obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
      refine mem_imgSet.mpr ⟨x, hxS, ?_⟩
      simp only [evalWord_singleton, RystsovSinkDFA, ha0, ↓reduceIte]
      have hx1 : x.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [hx1]
    have hle : ∑ x ∈ S.erase p1, x.val ≤ ∑ x ∈ imgSet (RystsovSinkDFA n hn) [a] S, x.val :=
      Finset.sum_le_sum_of_subset hsub
    by_cases h1 : p1 ∈ S
    · have hsum := Finset.add_sum_erase S (fun x : Fin n => x.val) h1
      have hp1v : p1.val = 1 := rfl
      omega
    · rw [Finset.erase_eq_of_notMem h1] at hle
      omega
  · -- Letter `a` (`1 ≤ a < n - 1`) is the involution swapping `u = a` and `v = a + 1`.
    let v : Fin n := ⟨a.val + 1, by have := a.isLt; omega⟩
    have hδ_inj : Function.Injective (fun x : Fin n => (RystsovSinkDFA n hn).δ x a) := by
      have hinv : Function.Involutive (fun x : Fin n => (RystsovSinkDFA n hn).δ x a) := by
        intro x
        simp only [RystsovSinkDFA, ha0, ↓reduceIte]
        by_cases hxu : x.val = a.val
        · simp [hxu]
          exact Fin.ext hxu.symm
        · by_cases hxv : x.val = a.val + 1
          · simp [hxv]
            exact Fin.ext hxv.symm
          · simp [hxu, hxv]
      exact hinv.injective
    have himg : ∑ y ∈ imgSet (RystsovSinkDFA n hn) [a] S, y.val =
        ∑ x ∈ S, ((RystsovSinkDFA n hn).δ x a).val := by
      simp only [imgSet, evalWord_singleton]
      rw [Finset.sum_image (fun x _ y _ h => hδ_inj h)]
    rw [himg]
    have hpt : ∀ x ∈ S, x.val ≤ ((RystsovSinkDFA n hn).δ x a).val + (if x = v then 1 else 0) := by
      intro x _
      simp only [RystsovSinkDFA, ha0, ↓reduceIte]
      by_cases hxu : x.val = a.val
      · have hne : x ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
        simp [hxu, hne]
      · by_cases hxv : x.val = a.val + 1
        · have heq : x = v := Fin.ext hxv
          simp [hxv]
          simp [heq]
        · have hne : x ≠ v := fun h => hxv (congrArg Fin.val h)
          simp [hxu, hxv, hne]
    have hsum_le : ∑ x ∈ S, x.val ≤
        ∑ x ∈ S, (((RystsovSinkDFA n hn).δ x a).val + if x = v then 1 else 0) :=
      Finset.sum_le_sum hpt
    rw [Finset.sum_add_distrib] at hsum_le
    have hite_le : (∑ x ∈ S, if x = v then (1 : ℕ) else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> omega
    omega

lemma rystsovSinkDFA_potential_word (n : ℕ) (hn : 2 ≤ n)
    (w : List (Fin (n - 1))) (S : Finset (Fin n)) :
    ∑ x ∈ S, x.val ≤ (∑ x ∈ imgSet (RystsovSinkDFA n hn) w S, x.val) + w.length := by
  induction w generalizing S with
  | nil => simp
  | cons a t ih =>
    rw [imgSet_cons, List.length_cons]
    have h1 := rystsovSinkDFA_potential_step n hn a S
    have h2 := ih (imgSet (RystsovSinkDFA n hn) [a] S)
    omega

/-- Helper word sweeping state `k` (`1 ≤ k < n`) down to `0` in `k` steps inside $\mathcal{R}_n^{\mathrm{sink}}$. -/
def rystsovSweep (n : ℕ) (hn : 2 ≤ n) : ∀ k : ℕ, k < n → List (Fin (n - 1))
  | 0, _ => []
  | 1, _ => [⟨0, by omega⟩]
  | k + 2, hk => ⟨k + 1, by omega⟩ :: rystsovSweep n hn (k + 1) (by omega)

lemma rystsovSweep_length (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    (rystsovSweep n hn k hk).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [rystsovSweep, List.length_cons]
      rw [ih (by omega)]

/-- Clean sweep word: `a_{k-1}, a_{k-2}, ..., a_1, a_0` maps `0 ↦ 0`, `k ↦ 0`, and fixes every `j > k`! -/
lemma rystsovSweep_on_high (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    ∀ q : Fin n, (q.val = 0 ∨ q.val ≥ k) →
      (evalWord (RystsovSinkDFA n hn) q (rystsovSweep n hn k hk)).val = 0 ∨
      (evalWord (RystsovSinkDFA n hn) q (rystsovSweep n hn k hk)).val ≥ k + 1 := by
  induction k with
  | zero =>
    intro q _
    simp only [rystsovSweep, evalWord_nil]
    omega
  | succ k ih =>
    cases k with
    | zero =>
      intro q hq
      simp only [rystsovSweep, evalWord_singleton, RystsovSinkDFA, ↓reduceIte]
      split_ifs with h1
      · left; rfl
      · rcases hq with h0 | hge
        · left; exact h0
        · right; omega
    | succ k =>
      intro q hq
      simp only [rystsovSweep, evalWord_cons]
      set q1 := (RystsovSinkDFA n hn).δ q ⟨k + 1, by omega⟩
      have hne0 : (⟨k + 1, by omega⟩ : Fin (n - 1)).val ≠ 0 := by simp
      have hq1 : q1.val = 0 ∨ q1.val = k + 1 ∨ q1.val ≥ k + 3 := by
        simp only [q1, RystsovSinkDFA, hne0, ↓reduceIte]
        rcases hq with h0 | hge
        · left
          simp [h0]
        · by_cases h2 : q.val = k + 2
          · right; left
            simp [h2]
          · right; right
            have h1 : q.val ≠ k + 1 := by omega
            simp [h1, h2]
            omega
      -- Notice `rystsovSweep (k + 1)` only uses letters `≤ k`, so it fixes every state `≥ k + 2`!
      have hfix_high : ∀ m : ℕ, (hm : m < n) → ∀ x : Fin n, m + 1 ≤ x.val →
          evalWord (RystsovSinkDFA n hn) x (rystsovSweep n hn m hm) = x := by
        intro m
        induction m with
        | zero => intro _ x _; rfl
        | succ m ihm =>
          cases m with
          | zero =>
            intro _ x hx
            simp only [rystsovSweep, evalWord_singleton, RystsovSinkDFA, ↓reduceIte]
            have hx1 : x.val ≠ 1 := by omega
            simp [hx1]
          | succ m =>
            intro hm x hx
            simp only [rystsovSweep, evalWord_cons]
            have hxfix : (RystsovSinkDFA n hn).δ x ⟨m + 1, by omega⟩ = x := by
              simp only [RystsovSinkDFA]
              have h1 : x.val ≠ m + 1 := by omega
              have h2 : x.val ≠ m + 2 := by omega
              simp [h1, h2]
            rw [hxfix]
            exact ihm (by omega) x (by omega)
      rcases hq1 with h0 | hmid | hhi
      · have := ih (by omega) q1 (Or.inl h0)
        rcases this with hz | hge
        · left; exact hz
        · exfalso
          have hzero : evalWord (RystsovSinkDFA n hn) q1 (rystsovSweep n hn (k + 1) (by omega)) = ⟨0, by omega⟩ := by
            have : q1 = ⟨0, by omega⟩ := Fin.ext h0
            rw [this]
            exact evalWord_sink (rystsovSinkDFA_isSinkState_zero n hn) _
          rw [hzero] at hge
          simp at hge
      · have hres := ih (by omega) q1 (Or.inr (by omega))
        rcases hres with hz | hge
        · left; exact hz
        · exfalso
          have hExact : ∀ m : ℕ, (hm : m < n) →
              (evalWord (RystsovSinkDFA n hn) ⟨m, hm⟩ (rystsovSweep n hn m hm)).val = 0 := by
            intro m
            induction m with
            | zero => intro _; rfl
            | succ m ihm =>
              cases m with
              | zero =>
                intro _
                simp [rystsovSweep, RystsovSinkDFA]
              | succ m =>
                intro hm
                simp only [rystsovSweep, evalWord_cons]
                have hstep : (RystsovSinkDFA n hn).δ ⟨m + 2, hm⟩ ⟨m + 1, by omega⟩ = ⟨m + 1, by omega⟩ := by
                  simp [RystsovSinkDFA]
                rw [hstep]
                exact ihm (by omega)
          have hq1eq : q1 = ⟨k + 1, by omega⟩ := Fin.ext hmid
          rw [hq1eq, hExact (k + 1) (by omega)] at hge
          omega
      · right
        rw [hfix_high (k + 1) (by omega) q1 (by omega)]
        omega

/-- Full synchronizing word for $\mathcal{R}_n^{\mathrm{sink}}$ of length `n(n-1)/2`:
    `rystsovSweep 1 ++ rystsovSweep 2 ++ ... ++ rystsovSweep (n-1)`. -/
def rystsovSyncWordAux (n : ℕ) (hn : 2 ≤ n) : ∀ k : ℕ, k < n → List (Fin (n - 1))
  | 0, _ => []
  | k + 1, hk => rystsovSyncWordAux n hn k (by omega) ++ rystsovSweep n hn (k + 1) hk

lemma rystsovSyncWordAux_length (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    (rystsovSyncWordAux n hn k hk).length = k * (k + 1) / 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rystsovSyncWordAux, List.length_append, rystsovSweep_length, ih (by omega)]
    rw [show k + 1 + 1 = k + 2 by omega]
    have hpar : k * (k + 1) % 2 = 0 := by
      by_cases h : k % 2 = 0
      · rw [Nat.mul_mod, h]; simp
      · have : (k + 1) % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
    have hpar2 : (k + 1) * (k + 2) % 2 = 0 := by
      by_cases h : (k + 1) % 2 = 0
      · rw [Nat.mul_mod, h]; simp
      · have : (k + 2) % 2 = 0 := by omega
        rw [Nat.mul_mod, this]; simp
    have halg : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 2) := by ring
    omega

lemma rystsovSyncWordAux_effect (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k < n) :
    ∀ q : Fin n,
      (evalWord (RystsovSinkDFA n hn) q (rystsovSyncWordAux n hn k hk)).val = 0 ∨
      (evalWord (RystsovSinkDFA n hn) q (rystsovSyncWordAux n hn k hk)).val ≥ k + 1 := by
  induction k with
  | zero =>
    intro q
    simp only [rystsovSyncWordAux, evalWord_nil]
    omega
  | succ k ih =>
    intro q
    simp only [rystsovSyncWordAux, evalWord_append]
    exact rystsovSweep_on_high n hn (k + 1) hk _ (ih (by omega) q)

/-- **Rystsov's Extremal Lower Bound & Exact Threshold (Rystsov 1997):**
    For every $n \ge 2$, $\mathcal{R}_n^{\mathrm{sink}}$ has exact reset threshold
    $\operatorname{rt}(\mathcal{R}_n^{\mathrm{sink}}) = \frac{n(n - 1)}{2}$. -/
theorem rystsovSinkDFA_exact_rt (n : ℕ) (hn : 2 ≤ n) :
    HasExactResetThreshold (RystsovSinkDFA n hn) (n * (n - 1) / 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · refine ⟨rystsovSyncWordAux n hn (n - 1) (by omega), ?_, ?_⟩
    · rw [rystsovSyncWordAux_length]
      congr 1
      have : n - 1 + 1 = n := by omega
      rw [this, mul_comm]
    · rw [isSyncWord_iff_exists_unique_target]
      refine ⟨⟨0, by omega⟩, fun q => ?_⟩
      have h := rystsovSyncWordAux_effect n hn (n - 1) (by omega) q
      apply Fin.ext
      rcases h with hz | hge
      · exact hz
      · have hlt := (evalWord (RystsovSinkDFA n hn) q (rystsovSyncWordAux n hn (n - 1) (by omega))).isLt
        omega
  · intro w hw
    have hpot := rystsovSinkDFA_potential_word n hn w Finset.univ
    -- Wait: since `0` is a sink, `imgSet w univ = {0}`, whose potential sum is `0`!
    rw [isSyncWord_iff_exists_unique_target] at hw
    obtain ⟨t, ht⟩ := hw
    have ht0 : t = ⟨0, by omega⟩ :=
      (ht ⟨0, by omega⟩).symm.trans (evalWord_sink (rystsovSinkDFA_isSinkState_zero n hn) w)
    subst ht0
    have himg0 : imgSet (RystsovSinkDFA n hn) w Finset.univ = {⟨0, by omega⟩} := by
      ext y
      simp only [mem_imgSet, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨q, hq⟩ => hq.symm.trans (ht q), fun hy => ⟨⟨0, by omega⟩, (ht _).trans hy.symm⟩⟩
    rw [himg0, Finset.sum_singleton] at hpot
    simp only [zero_add] at hpot
    have hsum_univ : ∑ x : Fin n, x.val = n * (n - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
      exact Finset.sum_range_id n
    rw [hsum_univ] at hpot
    exact hpot

end CernyAutomata
