/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.ThreeRegimeQuadratic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas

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
# Pure-Kernel DFA-to-Corank-Profile Bridge and Szykuła Lemma 2

De-bundles `SinkFreeCorankProfile` down to atomic published literature inputs by proving all
DFA-level linear-algebraic and combinatorial glue directly in pure-kernel Lean 4:

1. **`szykula_lemma2` (unconditional):** Proves Szykuła (2018) Lemma 2 directly on any finite
   `DFA Q α` via the pushforward Krylov subspace chain over `Q → ℚ`: for nonempty `T ⊂ S`,
   whenever some word `w` omits at least one member of `T` from the image of `S`
   (`¬ (T ⊆ imgSet A w S)`), there exists a word `w'` of length at most `|Q| - |T|` that either
   omits at least one member of `T` from the image of `S` (`¬ (T ⊆ imgSet A w' S)`) or strictly
   compresses `S`.
2. **`pin_frankl_dfa_bound`:** Derives `rt(A) ≤ pinFrankl n` for every synchronizing `n`-state
   DFA (`n ≥ 1`), conditional solely on the atomic external theorems `FranklSubsetCompBound A`
   (Frankl 1982) and `PinRank3Bound A` (Pin 1981 thesis / 1983; self-contained proof in
   de Bondt 2018/2022, `arXiv:1811.11660`; `λ_3 ≤ 9` for `n ≥ 4`), including telescoping
   and Pin's `-1` small-corank saving.
3. **`as24_sinkfree_dfa_bound_ge_159`:** Constructs a valid `SinkFreeCorankProfile |Q|` directly
   from any synchronizing sink-free `DFA Q α` (`|Q| ≥ 159`) conditional solely on the single
   atomic theorem `FranklSubsetCompBound A`, proving singleton-fiber union avoidance, pigeonhole
   including the odd endpoint `n = 2m + 1, r = m`, minimal gap choice, parity-bin grouping,
   synchronization-only handling of `T = S`, `szykula_lemma2` dispatch, word composition, and
   telescoping, then applying `as24_theorem_1_2_sinkfree_ge_159`.
4. **`as24_dfa_bound_all_n`:** Unifies small `n ≤ 158` (via the unshaved Frankl sum
   `(n^3 - n) / 6 ≤ as24ClosedPoly n`, needing only `FranklSubsetCompBound`), sink DFAs for
   `n ≥ 159` (`rystsov_sink_reset_threshold_le`, unconditional), and sink-free DFAs for `n ≥ 159`
   (`as24_sinkfree_dfa_bound_ge_159`) into a single DFA-level `≤ floor((8257/49923) n^3 + (1/5) n^2)`
   theorem across all synchronizing DFAs and all `n ≥ 1`, conditional solely on the single
   atomic external theorem `FranklSubsetCompBound A` (Frankl 1982).
-/

section SinkFreeBridge

namespace CernyAutomata

/-! ### Part 1: Unconditional Pure-Kernel Proof of Szykuła (2018) Lemma 2 -/

private def indVec {Q : Type*} [DecidableEq Q] (S : Finset Q) : Q → ℚ :=
  fun q => if q ∈ S then 1 else 0

private lemma indVec_ne_zero {Q : Type*} [DecidableEq Q] {S : Finset Q} (hS : S.Nonempty) :
    indVec S ≠ 0 := by
  obtain ⟨q, hq⟩ := hS
  intro h0
  have hq0 : indVec S q = 0 := congrFun h0 q
  simp [indVec, hq] at hq0

private lemma sum_indVec {Q : Type*} [Fintype Q] [DecidableEq Q] (S : Finset Q) :
    (∑ q : Q, indVec S q) = (S.card : ℚ) := by
  unfold indVec
  simp

private def pushOp {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (a : α) :
    (Q → ℚ) →ₗ[ℚ] (Q → ℚ) where
  toFun v y := ∑ x : Q, if A.δ x a = y then v x else 0
  map_add' u v := by
    ext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  map_smul' c v := by
    ext y
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp

private def applyPush {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) :
    List α → (Q → ℚ) →ₗ[ℚ] (Q → ℚ)
  | [] => LinearMap.id
  | a :: w => (pushOp A a).comp (applyPush A w)

private lemma applyPush_eval {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (u : List α) (v : Q → ℚ) (y : Q) :
    applyPush A u v y = ∑ x : Q, if evalWord A x u.reverse = y then v x else 0 := by
  induction u generalizing y with
  | nil =>
    simp only [applyPush, LinearMap.id_apply]
    have hsum : (∑ x : Q, if evalWord A x [].reverse = y then v x else 0) =
        ∑ x : Q, if x = y then v x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = y
      · subst hx; simp [evalWord]
      · simp [evalWord, hx]
    rw [hsum, Fintype.sum_ite_eq' y v]
  | cons a t ih =>
    simp only [applyPush, LinearMap.comp_apply, pushOp, LinearMap.coe_mk, AddHom.coe_mk,
      List.reverse_cons, evalWord_append, evalWord_singleton]
    simp_rw [ih]
    have hinner : ∀ z : Q,
        (if A.δ z a = y then ∑ x : Q, if evalWord A x t.reverse = z then v x else 0 else 0) =
        ∑ x : Q, if A.δ z a = y then (if evalWord A x t.reverse = z then v x else 0) else 0 := by
      intro z
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hstep : (∑ z : Q,
        if A.δ z a = y then (if evalWord A x t.reverse = z then v x else 0) else 0) =
        ∑ z : Q,
          if evalWord A x t.reverse = z then (if A.δ z a = y then v x else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> rfl
    rw [hstep, Fintype.sum_ite_eq (evalWord A x t.reverse) (fun z => if A.δ z a = y then v x else 0)]

private lemma sum_applyPush {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (u : List α) (v : Q → ℚ) :
    (∑ y : Q, applyPush A u v y) = ∑ x : Q, v x := by
  simp_rw [applyPush_eval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact Fintype.sum_ite_eq (evalWord A x u.reverse) (fun _ => v x)

private lemma applyPush_indVec_of_no_comp {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α)
    (u : List α) (S : Finset Q) (hcard : (imgSet A u.reverse S).card = S.card) :
    applyPush A u (indVec S) = indVec (imgSet A u.reverse S) := by
  have hinj : Set.InjOn (fun x : Q => evalWord A x u.reverse) S :=
    Finset.injOn_of_card_image_eq hcard
  ext y
  rw [applyPush_eval]
  by_cases hy : y ∈ imgSet A u.reverse S
  · rw [indVec, ite_eq_left hy]
    obtain ⟨x₀, hx₀S, hx₀y⟩ := mem_imgSet.mp hy
    have hsum : (∑ x : Q, if evalWord A x u.reverse = y then indVec S x else 0) =
        ∑ x : Q, if x = x₀ then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp [hx₀y, indVec, hx₀S]
      · rw [ite_eq_right hxx₀]
        by_cases hxS : x ∈ S
        · have hne : evalWord A x u.reverse ≠ y := fun heq =>
            hxx₀ (hinj hxS hx₀S (heq.trans hx₀y.symm))
          rw [ite_eq_right hne]
        · simp [indVec, hxS]
    rw [hsum, Fintype.sum_ite_eq' x₀ (fun _ => (1 : ℚ))]
  · rw [indVec, ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxS : x ∈ S
    · have hne : evalWord A x u.reverse ≠ y := fun heq => hy (mem_imgSet.mpr ⟨x, hxS, heq⟩)
      rw [ite_eq_right hne]
    · simp [indVec, hxS]

private lemma applyPush_indVec_eq_zero_of_not_mem {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (u : List α) (S : Finset Q) (y : Q) (hy : y ∉ imgSet A u.reverse S) :
    applyPush A u (indVec S) y = 0 := by
  rw [applyPush_eval]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hxS : x ∈ S
  · have hne : evalWord A x u.reverse ≠ y := fun heq => hy (mem_imgSet.mpr ⟨x, hxS, heq⟩)
    rw [ite_eq_right hne]
  · simp [indVec, hxS]

private def krylovChainQ {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (W0 : Submodule ℚ (Q → ℚ)) : ℕ → Submodule ℚ (Q → ℚ)
  | 0 => W0
  | k + 1 => krylovChainQ A W0 k ⊔ ⨆ a : α, (krylovChainQ A W0 k).map (pushOp A a)

private lemma krylovChainQ_mono {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (W0 : Submodule ℚ (Q → ℚ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    krylovChainQ A W0 k₁ ≤ krylovChainQ A W0 k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) le_sup_left

private lemma krylovChainQ_le_span {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (W0 : Submodule ℚ (Q → ℚ)) (k : ℕ) :
    krylovChainQ A W0 k ≤
      Submodule.span ℚ
        { x : Q → ℚ | ∃ w : List α, ∃ v ∈ W0, w.length ≤ k ∧ x = applyPush A w v } := by
  induction k with
  | zero =>
    intro v hv
    exact Submodule.subset_span ⟨[], v, hv, le_rfl, rfl⟩
  | succ k ih =>
    refine sup_le ?_ (iSup_le fun a => ?_)
    · refine le_trans ih (Submodule.span_mono ?_)
      rintro x ⟨w, v, hv, hlen, rfl⟩
      exact ⟨w, v, hv, Nat.le_succ_of_le hlen, rfl⟩
    · rw [Submodule.map_le_iff_le_comap]
      refine le_trans ih (Submodule.span_le.mpr ?_)
      rintro x ⟨w, v, hv, hlen, rfl⟩
      change pushOp A a (applyPush A w v) ∈ Submodule.span ℚ _
      exact Submodule.subset_span ⟨a :: w, v, hv, Nat.succ_le_succ hlen, rfl⟩

private lemma krylovChainQ_invariant_of_eq {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (W0 : Submodule ℚ (Q → ℚ)) (k : ℕ)
    (heq : krylovChainQ A W0 (k + 1) = krylovChainQ A W0 k) :
    ∀ w : List α, ∀ x ∈ krylovChainQ A W0 k, applyPush A w x ∈ krylovChainQ A W0 k := by
  intro w
  induction w with
  | nil =>
    intro x hx
    exact hx
  | cons a t ih =>
    intro x hx
    have htx : applyPush A t x ∈ krylovChainQ A W0 k := ih x hx
    have hmem : pushOp A a (applyPush A t x) ∈ krylovChainQ A W0 (k + 1) := by
      have hmap : pushOp A a (applyPush A t x) ∈ (krylovChainQ A W0 k).map (pushOp A a) :=
        Submodule.mem_map.mpr ⟨applyPush A t x, htx, rfl⟩
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a hmap)
    change pushOp A a (applyPush A t x) ∈ krylovChainQ A W0 k
    rwa [heq] at hmem

private def avoidSubspace {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S T : Finset Q) (t₀ : Q) : Submodule ℚ (Q → ℚ) where
  carrier := { v | (∀ t ∈ T, v t = v t₀) ∧ (∑ q : Q, v q) = (S.card : ℚ) * v t₀ }
  zero_mem' := by simp
  add_mem' := by
    rintro u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
    refine ⟨fun t ht => by simp [hu1 t ht, hv1 t ht], ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, hu2, hv2]
    ring
  smul_mem' := by
    rintro c v ⟨hv1, hv2⟩
    refine ⟨fun t ht => by simp [hv1 t ht], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hv2]
    ring

private lemma card_lt_of_ssubset {Q : Type*} [DecidableEq Q] {A B : Finset Q} (h : A ⊂ B) :
    A.card < B.card := by
  have hle : A.card ≤ B.card := Finset.card_le_card (le_of_lt h)
  have hne : A.card ≠ B.card := fun heq =>
    (ne_of_lt h) (Finset.eq_of_subset_of_card_le (le_of_lt h) (le_of_eq heq.symm))
  omega

private lemma finrank_avoidSubspace_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S T : Finset Q) (t₀ : Q) (hTS : T ⊂ S) :
    Module.finrank ℚ (avoidSubspace S T t₀) ≤ Fintype.card Q - T.card := by
  let I : Finset Q := Finset.univ \ T
  let res : avoidSubspace S T t₀ →ₗ[ℚ] (I → ℚ) :=
    { toFun := fun v i => v.1 i.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hres_inj : Function.Injective res := by
    intro u v huv
    apply Subtype.ext
    have hsub_mem : u.1 - v.1 ∈ avoidSubspace S T t₀ :=
      (avoidSubspace S T t₀).sub_mem u.2 v.2
    have hzero_out : ∀ q : Q, q ∉ T → (u.1 - v.1) q = 0 := by
      intro q hq
      have hqI : q ∈ I := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hq⟩
      have hEq := congrFun huv ⟨q, hqI⟩
      change u.1 q = v.1 q at hEq
      simp [Pi.sub_apply, hEq]
    have hsum_eq : (∑ q : Q, (u.1 - v.1) q) = ∑ q ∈ T, (u.1 - v.1) q := by
      symm
      exact Finset.sum_subset (Finset.subset_univ T) fun q _ hqT => hzero_out q hqT
    have hsum_T : (∑ q ∈ T, (u.1 - v.1) q) = (T.card : ℚ) * (u.1 - v.1) t₀ := by
      calc ∑ q ∈ T, (u.1 - v.1) q
          = ∑ _q ∈ T, (u.1 - v.1) t₀ := Finset.sum_congr rfl fun q hq => hsub_mem.1 q hq
        _ = (T.card : ℚ) * (u.1 - v.1) t₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hlt_card : T.card < S.card := card_lt_of_ssubset hTS
    have hlt_q : (T.card : ℚ) < (S.card : ℚ) := Nat.cast_lt.mpr hlt_card
    have hwt0 : (u.1 - v.1) t₀ = 0 := by
      have heq : (T.card : ℚ) * (u.1 - v.1) t₀ = (S.card : ℚ) * (u.1 - v.1) t₀ := by
        rw [← hsum_T, ← hsum_eq, hsub_mem.2]
      have hmul : ((S.card : ℚ) - (T.card : ℚ)) * (u.1 - v.1) t₀ = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact h0
    ext q
    by_cases hqT : q ∈ T
    · have hdiff : (u.1 - v.1) q = 0 := by rw [hsub_mem.1 q hqT, hwt0]
      simpa [Pi.sub_apply, sub_eq_zero] using hdiff
    · have hdiff : (u.1 - v.1) q = 0 := hzero_out q hqT
      simpa [Pi.sub_apply, sub_eq_zero] using hdiff
  have hfr : Module.finrank ℚ (avoidSubspace S T t₀) ≤ Module.finrank ℚ (I → ℚ) :=
    LinearMap.finrank_le_finrank_of_injective hres_inj
  have hpi : Module.finrank ℚ (I → ℚ) = I.card := by
    simp
  have hcard_union : I.card + T.card = Fintype.card Q := by
    have hd : Disjoint I T := by
      rw [Finset.disjoint_left]
      intro q hqI hqT
      exact (Finset.mem_sdiff.mp hqI).2 hqT
    have hu : I ∪ T = Finset.univ := by
      ext q
      simp only [I, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
      tauto
    have hc := Finset.card_union_of_disjoint hd
    rw [hu, Finset.card_univ] at hc
    omega
  omega

private lemma szykula_lemma2_aux {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (S T : Finset Q) (hTne : T.Nonempty) (hTS : T ⊂ S)
    (havoid : ∃ w : List α, ¬ (T ⊆ imgSet A w S)) :
    ∃ w' : List α, w'.length ≤ Fintype.card Q - T.card ∧
      (¬ (T ⊆ imgSet A w' S) ∨ IsCompWord A S w') := by
  by_contra hno
  push Not at hno
  obtain ⟨t₀, ht₀⟩ := hTne
  have hT_sub_S : T ⊆ S := le_of_lt hTS
  have hT_lt_S : T.card < S.card := card_lt_of_ssubset hTS
  have hS_le_n : S.card ≤ Fintype.card Q := Finset.card_le_univ S
  have hS_ne : S.Nonempty := ⟨t₀, hT_sub_S ht₀⟩
  let B : ℕ := Fintype.card Q - T.card
  let H : Submodule ℚ (Q → ℚ) := avoidSubspace S T t₀
  let W0 : Submodule ℚ (Q → ℚ) := Submodule.span ℚ ({indVec S} : Set (Q → ℚ))
  have hW0_dim : Module.finrank ℚ W0 = 1 :=
    finrank_span_singleton (indVec_ne_zero hS_ne)
  have hH_dim : Module.finrank ℚ H ≤ B :=
    finrank_avoidSubspace_le S T t₀ hTS
  have hle_H : ∀ k : ℕ, k ≤ B → krylovChainQ A W0 k ≤ H := by
    intro k hk
    refine le_trans (krylovChainQ_le_span A W0 k) (Submodule.span_le.mpr ?_)
    rintro x ⟨u, v, hv, hulen, rfl⟩
    have hspan_le : W0 ≤ Submodule.comap (applyPush A u) H := by
      refine Submodule.span_le.mpr ?_
      intro g hg
      rw [Set.mem_singleton_iff.mp hg]
      change applyPush A u (indVec S) ∈ H
      have hrev_len : u.reverse.length ≤ B := by simpa using le_trans hulen hk
      obtain ⟨hT_sub, hnot_comp⟩ := hno u.reverse hrev_len
      have hcard_eq : (imgSet A u.reverse S).card = S.card := by
        unfold IsCompWord at hnot_comp
        have hle := card_imgSet_le A u.reverse S
        omega
      rw [applyPush_indVec_of_no_comp A u S hcard_eq]
      refine ⟨fun t ht => ?_, ?_⟩
      · simp [indVec, hT_sub ht, hT_sub ht₀]
      · rw [sum_indVec, hcard_eq]
        simp [indVec, hT_sub ht₀]
    exact hspan_le hv
  have hstrict : ∀ k : ℕ, k < B → krylovChainQ A W0 k < krylovChainQ A W0 (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (krylovChainQ_mono A W0 (Nat.le_succ k)) fun heq => ?_
    obtain ⟨w, hw⟩ := havoid
    have hmem_k : applyPush A w.reverse (indVec S) ∈ krylovChainQ A W0 k :=
      krylovChainQ_invariant_of_eq A W0 k heq.symm w.reverse (indVec S)
        (krylovChainQ_mono A W0 (Nat.zero_le k) (Submodule.subset_span (Set.mem_singleton _)))
    have hmem_H : applyPush A w.reverse (indVec S) ∈ H := hle_H k (le_of_lt hk) hmem_k
    have hex_t1 : ∃ t₁ ∈ T, t₁ ∉ imgSet A w S := by
      by_contra hall
      push Not at hall
      exact hw (fun t ht => hall t ht)
    obtain ⟨t₁, ht₁T, ht₁_not⟩ := hex_t1
    have hzero_t1 : applyPush A w.reverse (indVec S) t₁ = 0 :=
      applyPush_indVec_eq_zero_of_not_mem A w.reverse S t₁ (by simpa using ht₁_not)
    have hzero_t0 : applyPush A w.reverse (indVec S) t₀ = 0 :=
      (hmem_H.1 t₁ ht₁T).symm.trans hzero_t1
    have hsum_zero : (∑ q : Q, applyPush A w.reverse (indVec S) q) = 0 := by
      rw [hmem_H.2, hzero_t0, mul_zero]
    have hsum_pos : (∑ q : Q, applyPush A w.reverse (indVec S) q) = (S.card : ℚ) := by
      rw [sum_applyPush, sum_indVec]
    have hS_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hdim_step : ∀ k : ℕ, k ≤ B → 1 + k ≤ Module.finrank ℚ (krylovChainQ A W0 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      change 1 + 0 ≤ Module.finrank ℚ W0
      omega
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hlt : Module.finrank ℚ (krylovChainQ A W0 k) <
          Module.finrank ℚ (krylovChainQ A W0 (k + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      omega
  have htop : Module.finrank ℚ (krylovChainQ A W0 B) ≤ Module.finrank ℚ H :=
    Submodule.finrank_mono (hle_H B le_rfl)
  have hB_dim := hdim_step B le_rfl
  omega

/-! ### Part 2: Corank Thresholds, Gaps, Telescoping, and Pin–Frankl DFA Bound -/

private lemma sinkFree_avoidable {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) (hsf : IsSinkFree A) (q : Q) :
    ∃ w : List α, IsAvoidWord A q w := by
  have : Nonempty Q := ⟨q⟩
  obtain ⟨ws, hws⟩ := hsync
  obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A ws).mp hws
  by_cases htq : t = q
  · subst htq
    have hnot_sink : ¬ IsSinkState A t := hsf t
    unfold IsSinkState at hnot_sink
    push Not at hnot_sink
    obtain ⟨a, ha⟩ := hnot_sink
    refine ⟨ws ++ [a], ?_⟩
    unfold IsAvoidWord
    intro hmem
    obtain ⟨p, _, hp⟩ := mem_imgSet.mp hmem
    rw [evalWord_append, ht p, evalWord_singleton] at hp
    exact ha hp
  · refine ⟨ws, ?_⟩
    unfold IsAvoidWord
    intro hmem
    obtain ⟨p, _, hp⟩ := mem_imgSet.mp hmem
    rw [ht p] at hp
    exact htq hp

private noncomputable def corankThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (j : ℕ) : ℕ :=
  open Classical in
  if h : ∃ l : ℕ, ∃ w : List α,
      w.length = l ∧ (imgSet A w Finset.univ).card ≤ Fintype.card Q - j then
    Nat.find h
  else 0

private lemma corankThreshold_spec {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (j : ℕ) (hj : j ≤ Fintype.card Q - 1) :
    (∃ w : List α, w.length = corankThreshold A j ∧
      (imgSet A w Finset.univ).card ≤ Fintype.card Q - j) ∧
    (∀ w : List α, (imgSet A w Finset.univ).card ≤ Fintype.card Q - j →
      corankThreshold A j ≤ w.length) := by
  classical
  have hex : ∃ l : ℕ, ∃ w : List α,
      w.length = l ∧ (imgSet A w Finset.univ).card ≤ Fintype.card Q - j := by
    obtain ⟨ws, hws⟩ := hsync
    unfold IsSyncWord at hws
    exact ⟨ws.length, ws, rfl, by omega⟩
  have heq : corankThreshold A j = Nat.find hex := dite_eq_left hex
  rw [heq]
  refine ⟨Nat.find_spec hex, fun w hw => ?_⟩
  by_contra hlt
  exact Nat.find_min hex (by omega) ⟨w, rfl, hw⟩

private lemma corankThreshold_zero {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A) :
    corankThreshold A 0 = 0 := by
  have hle := (corankThreshold_spec A hn hsync 0 (Nat.zero_le _)).2 []
    (by simp [imgSet_nil])
  simp at hle
  omega

private lemma corankThreshold_mono {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ Fintype.card Q - 1) :
    corankThreshold A j₁ ≤ corankThreshold A j₂ := by
  obtain ⟨w, hwlen, hwcard⟩ := (corankThreshold_spec A hn hsync j₂ hj₂).1
  have hle := (corankThreshold_spec A hn hsync j₁ (le_trans h12 hj₂)).2 w (by omega)
  omega

private noncomputable def corankGap {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (j : ℕ) : ℕ :=
  corankThreshold A (j + 1) - corankThreshold A j

private lemma sum_corankGap_range {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (k : ℕ) (hk : k ≤ Fintype.card Q - 1) :
    ∑ j ∈ Finset.range k, corankGap A j = corankThreshold A k := by
  induction k with
  | zero =>
    simp [corankThreshold_zero A hn hsync]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hmono : corankThreshold A k ≤ corankThreshold A (k + 1) :=
      corankThreshold_mono A hn hsync (Nat.le_succ k) hk
    unfold corankGap
    change corankThreshold A k + (corankThreshold A (k + 1) - corankThreshold A k) =
      corankThreshold A (k + 1)
    omega

private lemma sum_corankGap_Ico {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (a b : ℕ) (hab : a ≤ b) (hb : b ≤ Fintype.card Q - 1) :
    corankThreshold A a + ∑ j ∈ Finset.Ico a b, corankGap A j = corankThreshold A b := by
  have hunion : Finset.range a ∪ Finset.Ico a b = Finset.range b := by
    ext x
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
  have hsum := Finset.sum_union hdisj (f := corankGap A)
  rw [hunion, sum_corankGap_range A hn hsync b hb,
    sum_corankGap_range A hn hsync a (le_trans hab hb)] at hsum
  exact hsum.symm

private lemma corankThreshold_one {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 2 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) :
    corankThreshold A 1 = 1 := by
  have hle1 : corankThreshold A 1 ≤ 1 := by
    obtain ⟨w, hwlen, hwcomp⟩ := hFrankl Finset.univ (by simp; omega)
    unfold IsCompWord at hwcomp
    simp only [Finset.card_univ, Nat.sub_self] at hwlen hwcomp
    have hbound : corankThreshold A 1 ≤ w.length :=
      (corankThreshold_spec A (by omega) hsync 1 (by omega)).2 w (by omega)
    norm_num at hwlen
    omega
  have hge1 : 1 ≤ corankThreshold A 1 := by
    obtain ⟨w, hwlen, hwcard⟩ := (corankThreshold_spec A (by omega) hsync 1 (by omega)).1
    cases w with
    | nil =>
      simp [imgSet_nil] at hwcard
      omega
    | cons _ _ =>
      simp only [List.length_cons] at hwlen
      omega
  omega

private lemma corankGap_frankl {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) (j : ℕ) (hj : j < Fintype.card Q - 1) :
    corankGap A j ≤ (j + 1) * (j + 2) / 2 := by
  obtain ⟨u, hulen, hucard⟩ := (corankThreshold_spec A hn hsync j (by omega)).1
  set S := imgSet A u Finset.univ
  by_cases hlt : S.card < Fintype.card Q - j
  · have hle := (corankThreshold_spec A hn hsync (j + 1) (by omega)).2 u
      (by change S.card ≤ Fintype.card Q - (j + 1); omega)
    unfold corankGap
    omega
  · have hSeq : S.card = Fintype.card Q - j := by omega
    obtain ⟨w, hwlen, hwcomp⟩ := hFrankl S (by omega)
    unfold IsCompWord at hwcomp
    have hcomp_card : (imgSet A (u ++ w) Finset.univ).card ≤ Fintype.card Q - (j + 1) := by
      rw [imgSet_append]
      change (imgSet A w S).card ≤ Fintype.card Q - (j + 1)
      omega
    have hle := (corankThreshold_spec A hn hsync (j + 1) (by omega)).2 (u ++ w) hcomp_card
    rw [List.length_append, hulen] at hle
    have hdiff : Fintype.card Q - S.card = j := by omega
    rw [hdiff] at hwlen
    unfold corankGap
    omega

private lemma hasResetThresholdAtMost_of_corankThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (k : ℕ) (hk : corankThreshold A (Fintype.card Q - 1) ≤ k) :
    HasResetThresholdAtMost A k := by
  obtain ⟨w, hwlen, hwcard⟩ := (corankThreshold_spec A hn hsync (Fintype.card Q - 1) le_rfl).1
  obtain ⟨q₀, _⟩ := Finset.card_pos.mp
    (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset Q).card)
  have hpos : 1 ≤ (imgSet A w Finset.univ).card :=
    Finset.card_pos.mpr ⟨evalWord A q₀ w, mem_imgSet.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩⟩
  refine ⟨w, by omega, ?_⟩
  unfold IsSyncWord
  omega

private lemma sum_frankl_tri (k : ℕ) :
    6 * ∑ j ∈ Finset.range k, (j + 1) * (j + 2) / 2 = k * (k + 1) * (k + 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h2 : 2 * ((k + 1) * (k + 2) / 2) = (k + 1) * (k + 2) := by
      have hdiv := Nat.div_add_mod k 2
      have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have hdvd : 2 ∣ (k + 1) * (k + 2) := ⟨(k + 1) * (k / 2 + 1), by nlinarith⟩
        exact Nat.mul_div_cancel' hdvd
      · have hdvd : 2 ∣ (k + 1) * (k + 2) := ⟨(k / 2 + 1) * (k + 2), by nlinarith⟩
        exact Nat.mul_div_cancel' hdvd
    have h6 : 6 * ((k + 1) * (k + 2) / 2) = 3 * ((k + 1) * (k + 2)) := by omega
    rw [h6]
    ring

private lemma pin_frankl_dfa_bound_aux {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) (hPin : PinRank3Bound A) :
    HasResetThresholdAtMost A (pinFrankl (Fintype.card Q)) := by
  apply hasResetThresholdAtMost_of_corankThreshold A hn hsync
  set n := Fintype.card Q
  by_cases hn3 : n ≤ 3
  · unfold pinFrankl
    simp only [hn3, ↓reduceIte]
    by_cases hn1 : n = 1
    · have h0 : n - 1 = 0 := by omega
      rw [h0, corankThreshold_zero A hn hsync]
      exact Nat.zero_le _
    · by_cases hn2 : n = 2
      · have h1 : n - 1 = 1 := by omega
        rw [h1, corankThreshold_one A (by omega) hsync hFrankl]
        decide
      · have hsum := sum_corankGap_range A hn hsync 2 (by omega)
        have h2 : n - 1 = 2 := by omega
        rw [h2, ← hsum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add]
        have hg0 := corankGap_frankl A hn hsync hFrankl 0 (by omega)
        have hg1 := corankGap_frankl A hn hsync hFrankl 1 (by omega)
        norm_num at hg0 hg1 ⊢
        omega
  · have hn4 : 4 ≤ n := by omega
    unfold pinFrankl
    simp only [hn3, ↓reduceIte]
    obtain ⟨w₃, hw₃len, hw₃card⟩ := hPin hn4
    have hlam3 : corankThreshold A 3 ≤ 9 := by
      have hle := (corankThreshold_spec A hn hsync 3 (by omega)).2 w₃ hw₃card
      omega
    have htel := sum_corankGap_Ico A hn hsync 3 (n - 1) (by omega) le_rfl
    have hsum_ico : ∑ j ∈ Finset.Ico 3 (n - 1), corankGap A j ≤
        ∑ j ∈ Finset.Ico 3 (n - 1), (j + 1) * (j + 2) / 2 :=
      Finset.sum_le_sum fun j hj =>
        corankGap_frankl A hn hsync hFrankl j (Finset.mem_Ico.mp hj).2
    have hsplit : ∑ j ∈ Finset.range 3, (j + 1) * (j + 2) / 2 +
        ∑ j ∈ Finset.Ico 3 (n - 1), (j + 1) * (j + 2) / 2 =
        ∑ j ∈ Finset.range (n - 1), (j + 1) * (j + 2) / 2 := by
      have hunion : Finset.range 3 ∪ Finset.Ico 3 (n - 1) = Finset.range (n - 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 3) (Finset.Ico 3 (n - 1)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hfirst3 : ∑ j ∈ Finset.range 3, (j + 1) * (j + 2) / 2 = 10 := by decide
    have htri := sum_frankl_tri (n - 1)
    have hcube : (n - 1) * (n - 1 + 1) * (n - 1 + 2) = n ^ 3 - n := by
      have hn3_ge : n ≤ n ^ 3 := by
        have : n ^ 3 = n * n * n := by ring
        nlinarith
      zify [show 1 ≤ n by omega, hn3_ge]
      ring
    rw [hcube] at htri
    have hdiv6 : ∑ j ∈ Finset.range (n - 1), (j + 1) * (j + 2) / 2 = (n ^ 3 - n) / 6 := by
      omega
    omega

private lemma frankl_dfa_bound_aux {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) :
    HasResetThresholdAtMost A ((Fintype.card Q ^ 3 - Fintype.card Q) / 6) := by
  apply hasResetThresholdAtMost_of_corankThreshold A hn hsync
  set n := Fintype.card Q
  have htel := sum_corankGap_range A hn hsync (n - 1) le_rfl
  have hsum : ∑ j ∈ Finset.range (n - 1), corankGap A j ≤
      ∑ j ∈ Finset.range (n - 1), (j + 1) * (j + 2) / 2 :=
    Finset.sum_le_sum fun j hj =>
      corankGap_frankl A hn hsync hFrankl j (Finset.mem_range.mp hj)
  have htri := sum_frankl_tri (n - 1)
  have hcube : (n - 1) * (n - 1 + 1) * (n - 1 + 2) = n ^ 3 - n := by
    have hn2_ge : 1 ≤ n * n := by nlinarith
    have hn3_ge : n ≤ n ^ 3 := by
      calc n = n * 1 := (Nat.mul_one n).symm
        _ ≤ n * (n * n) := Nat.mul_le_mul_left n hn2_ge
        _ = n ^ 3 := by ring
    zify [show 1 ≤ n by omega, hn3_ge]
    ring
  rw [hcube] at htri
  have hdiv6 : ∑ j ∈ Finset.range (n - 1), (j + 1) * (j + 2) / 2 = (n ^ 3 - n) / 6 := by
    omega
  omega

private lemma frankl_le_as24ClosedPoly_small (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 158) :
    (n ^ 3 - n) / 6 ≤ as24ClosedPoly n := by
  by_cases h158 : n = 158
  · subst h158
    unfold as24ClosedPoly
    decide
  · unfold as24ClosedPoly
    have hle : ((n ^ 3 - n) / 6) * 249615 ≤ 41285 * n ^ 3 + 49923 * n ^ 2 := by
      have h6 : 6 * ((n ^ 3 - n) / 6) = n ^ 3 - n := Nat.mul_div_cancel' (six_dvd_cube_sub n)
      have hn2_ge : 1 ≤ n * n := by nlinarith
      have hn3_ge : n ≤ n ^ 3 := by
        calc n = n * 1 := (Nat.mul_one n).symm
          _ ≤ n * (n * n) := Nat.mul_le_mul_left n hn2_ge
          _ = n ^ 3 := by ring
      zify [hn3_ge] at h6 ⊢
      have hn_lo : (1 : ℤ) ≤ n := by exact_mod_cast hn1
      have hn_hi : (n : ℤ) ≤ 157 := by exact_mod_cast (show n ≤ 157 by omega)
      have h99 : (0 : ℤ) ≤ (99846 - 635 * (n : ℤ)) * (n : ℤ) ^ 2 + 83205 * (n : ℤ) := by
        nlinarith [sq_nonneg (n : ℤ)]
      linarith
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hle

/-! ### Part 3: Full DFA-to-`SinkFreeCorankProfile` Construction (Singleton Fibers, Bin Grouping, Odd Endpoint) -/

private lemma fiber_card_sum {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (u : List α) :
    ∑ y ∈ imgSet A u Finset.univ,
      (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card = Fintype.card Q := by
  have h1 : ∀ y : Q,
      (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card =
        ∑ p : Q, if evalWord A p u = y then (1 : ℕ) else 0 := by
    intro y
    simp [Finset.sum_boole]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ p : Q,
      (∑ y ∈ imgSet A u Finset.univ, if evalWord A p u = y then (1 : ℕ) else 0) = 1 := by
    intro p
    have hmem : evalWord A p u ∈ imgSet A u Finset.univ :=
      mem_imgSet.mpr ⟨p, Finset.mem_univ p, rfl⟩
    simp [hmem]
  simp [h2]

private lemma parity_bin_group_bound (δ : ℕ → ℕ) (τ ρ r : ℕ)
    (hτρ : τ ≤ ρ) (hbound : ∀ j : ℕ, 1 ≤ j → j < τ → δ j ≤ 2 * r) :
    ∑ j ∈ Finset.Ico 1 τ, δ j ≤
      2 * ∑ t ∈ Finset.Icc 1 r,
        t * ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card := by
  have hrhs_eq :
      2 * ∑ t ∈ Finset.Icc 1 r,
          t * ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card =
      ∑ j ∈ Finset.Ico 1 ρ,
        ∑ t ∈ Finset.Icc 1 r,
          if 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t then 2 * t else 0 := by
    rw [Finset.mul_sum]
    have hterm : ∀ t ∈ Finset.Icc 1 r,
        2 * (t * ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card) =
        ∑ j ∈ Finset.Ico 1 ρ, if 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t then 2 * t else 0 := by
      intro t _
      have hcard :
          ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card =
          ∑ j ∈ Finset.Ico 1 ρ, if 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t then (1 : ℕ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  rw [hrhs_eq]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hτρ))
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjτ : j < τ := (Finset.mem_Ico.mp hj).2
  have hdj : δ j ≤ 2 * r := hbound j hj1 hjτ
  by_cases h0 : δ j = 0
  · rw [h0]
    exact Nat.zero_le _
  · set t₀ := (δ j + 1) / 2
    have ht₀_mem : t₀ ∈ Finset.Icc 1 r := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ht₀_bin : 2 * t₀ - 1 ≤ δ j ∧ δ j ≤ 2 * t₀ := ⟨by omega, by omega⟩
    have hsingle := Finset.single_le_sum
      (f := fun t => if 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t then 2 * t else 0)
      (fun _ _ => Nat.zero_le _) ht₀_mem
    rw [ite_eq_left ht₀_bin] at hsingle
    omega

private noncomputable def sinkFreeCorankProfileOfDFA {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 2 ≤ Fintype.card Q)
    (hsync : IsSynchronizing A) (hsf : IsSinkFree A)
    (hFrankl : FranklSubsetCompBound A) : SinkFreeCorankProfile (Fintype.card Q) where
  δ := corankGap A
  δ_zero := by
    unfold corankGap
    rw [corankThreshold_one A hn hsync hFrankl, corankThreshold_zero A (by omega) hsync]
  δ_frankl j hj := corankGap_frankl A (by omega) hsync hFrankl j hj
  avoid_or_compress ρ hρ1 hρm hδρ hδlt r hrρ hrm := by
    classical
    set n := Fintype.card Q
    set m := (n - 1) / 2
    have hr_lt_nm1 : r < n - 1 := by omega
    obtain ⟨u, hulen, hucard⟩ := (corankThreshold_spec A (by omega) hsync r (by omega)).1
    set Im : Finset Q := imgSet A u Finset.univ
    by_cases hskip : Im.card < n - r
    · have hle := (corankThreshold_spec A (by omega) hsync (r + 1) (by omega)).2 u
        (by change Im.card ≤ n - (r + 1); omega)
      have h0 : corankGap A r = 0 := by unfold corankGap; omega
      rw [h0]
      exact Nat.zero_le _
    · have hIm_card : Im.card = n - r := by omega
      -- Singleton-fiber union `T` (antecedents whose image has fiber cardinality 1)
      let Im₁ : Finset Q :=
        Im.filter (fun y => (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card = 1)
      let Im₂ : Finset Q :=
        Im.filter (fun y => 2 ≤ (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card)
      let T : Finset Q :=
        Finset.univ.filter (fun p : Q =>
          (Finset.univ.filter (fun p' : Q => evalWord A p' u = evalWord A p u)).card = 1)
      have hIm_disj : Disjoint Im₁ Im₂ := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        have c1 := (Finset.mem_filter.mp h1).2
        have c2 := (Finset.mem_filter.mp h2).2
        omega
      have hIm_union : Im₁ ∪ Im₂ = Im := by
        ext y
        simp only [Im₁, Im₂, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
        · intro hy
          obtain ⟨p, _, hp⟩ := mem_imgSet.mp hy
          have hpos : 1 ≤ (Finset.univ.filter (fun p' : Q => evalWord A p' u = y)).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
          by_cases h1 : (Finset.univ.filter (fun p' : Q => evalWord A p' u = y)).card = 1
          · exact Or.inl ⟨hy, h1⟩
          · exact Or.inr ⟨hy, by omega⟩
      have hIm_sum_card : Im₁.card + Im₂.card = Im.card := by
        rw [← Finset.card_union_of_disjoint hIm_disj, hIm_union]
      have hT_eq_Im₁ : T.card = Im₁.card := by
        refine Finset.card_bij (fun p _ => evalWord A p u) ?_ ?_ ?_
        · intro p hp
          have hp1 := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨mem_imgSet.mpr ⟨p, Finset.mem_univ p, rfl⟩, hp1⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hcard1 := (Finset.mem_filter.mp hp₁).2
          have hm1 : p₁ ∈ Finset.univ.filter (fun p' : Q => evalWord A p' u = evalWord A p₁ u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, rfl⟩
          have hm2 : p₂ ∈ Finset.univ.filter (fun p' : Q => evalWord A p' u = evalWord A p₁ u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, heq.symm⟩
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard1
          rw [hc, Finset.mem_singleton] at hm1 hm2
          exact hm1.trans hm2.symm
        · intro y hy
          have hy1 := (Finset.mem_filter.mp hy).2
          obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hy1
          have hpmem : p ∈ Finset.univ.filter (fun p' : Q => evalWord A p' u = y) := by
            rw [hp_eq]
            exact Finset.mem_singleton_self p
          have hpy : evalWord A p u = y := (Finset.mem_filter.mp hpmem).2
          refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩, hpy⟩
          simpa [hpy] using hy1
      have hIm_fib_bound : Im₁.card + 2 * Im₂.card ≤ n := by
        have hpart := fiber_card_sum A u
        change ∑ y ∈ Im, (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card = n at hpart
        rw [← hIm_union, Finset.sum_union hIm_disj] at hpart
        have hs1 : ∑ y ∈ Im₁, (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card =
            Im₁.card := by
          calc ∑ y ∈ Im₁, (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card
              = ∑ _y ∈ Im₁, (1 : ℕ) :=
                Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
            _ = Im₁.card := by simp
        have hs2 : 2 * Im₂.card ≤
            ∑ y ∈ Im₂, (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card := by
          calc 2 * Im₂.card
              = ∑ _y ∈ Im₂, (2 : ℕ) := by simp [mul_comm]
            _ ≤ ∑ y ∈ Im₂, (Finset.univ.filter (fun p : Q => evalWord A p u = y)).card :=
                Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
        omega
      -- Pigeonhole lower bound `|T| ≥ n - 2r ≥ 1` (holds including odd endpoint `n = 2m + 1, r = m`)
      have hT_card_ge : n - 2 * r ≤ T.card := by omega
      have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
      -- Avoiding any antecedent `a ∈ T` drops rank strictly below `n - r`
      have hmiss_drops : ∀ X : Finset Q, ¬ (T ⊆ X) → (imgSet A u X).card < n - r := by
        intro X hnot
        have hex_a : ∃ a ∈ T, a ∉ X := by
          by_contra hall
          push Not at hall
          exact hnot (fun a ha => hall a ha)
        obtain ⟨a, haT, haX⟩ := hex_a
        have ha1 := (Finset.mem_filter.mp haT).2
        have hsub : imgSet A u X ⊆ Im := imgSet_mono A u (Finset.subset_univ X)
        have hmem_Im : evalWord A a u ∈ Im := mem_imgSet.mpr ⟨a, Finset.mem_univ a, rfl⟩
        have hnot_mem : evalWord A a u ∉ imgSet A u X := by
          intro hm
          obtain ⟨p, hpX, hpeq⟩ := mem_imgSet.mp hm
          have hpm : p ∈ Finset.univ.filter (fun p' : Q => evalWord A p' u = evalWord A a u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpeq⟩
          have ham : a ∈ Finset.univ.filter (fun p' : Q => evalWord A p' u = evalWord A a u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ a, rfl⟩
          obtain ⟨c, hc⟩ := Finset.card_eq_one.mp ha1
          rw [hc, Finset.mem_singleton] at hpm ham
          have hpa : p = a := hpm.trans ham.symm
          exact haX (hpa ▸ hpX)
        have hss : imgSet A u X ⊂ Im :=
          lt_of_le_of_ne hsub (fun heq => hnot_mem (heq ▸ hmem_Im))
        have hlt := card_lt_of_ssubset hss
        omega
      -- Pick minimal `τ ∈ [1, ρ]` with `corankGap A τ > 2 * r`
      have hex_tau : ∃ j : ℕ, 1 ≤ j ∧ 2 * r < corankGap A j :=
        ⟨ρ, hρ1, by omega⟩
      let τ : ℕ := Nat.find hex_tau
      have hτ_spec : 1 ≤ τ ∧ 2 * r < corankGap A τ := Nat.find_spec hex_tau
      have hτ_le_ρ : τ ≤ ρ := Nat.find_min' hex_tau ⟨hρ1, by omega⟩
      have hτ_min : ∀ j : ℕ, 1 ≤ j → j < τ → corankGap A j ≤ 2 * r := by
        intro j hj1 hjlt
        by_contra hgt
        exact Nat.find_min hex_tau hjlt ⟨hj1, by omega⟩
      -- Bound `corankThreshold A τ` by parity-bin grouping
      have hlam_tau_le :
          corankThreshold A τ ≤
            1 + 2 * ∑ t ∈ Finset.Icc 1 r,
              t * ((Finset.Ico 1 ρ).filter
                (fun j => 2 * t - 1 ≤ corankGap A j ∧ corankGap A j ≤ 2 * t)).card := by
        have hsum := sum_corankGap_range A (by omega) hsync τ (by omega)
        have hsplit0 : ∑ j ∈ Finset.range τ, corankGap A j =
            corankGap A 0 + ∑ j ∈ Finset.Ico 1 τ, corankGap A j := by
          have hunion : {0} ∪ Finset.Ico 1 τ = Finset.range τ := by
            ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico,
              Finset.mem_range]; omega
          have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 τ) := by
            rw [Finset.disjoint_left]; intro x h1 h2
            simp only [Finset.mem_singleton, Finset.mem_Ico] at h1 h2; omega
          rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
        have hg0 : corankGap A 0 = 1 := by
          unfold corankGap
          rw [corankThreshold_one A hn hsync hFrankl, corankThreshold_zero A (by omega) hsync]
        have hbin := parity_bin_group_bound (corankGap A) τ ρ r hτ_le_ρ hτ_min
        omega
      -- Realize `corankThreshold A τ` by word `v` and set `S := imgSet A v univ`
      obtain ⟨v, hvlen, hvcard⟩ := (corankThreshold_spec A (by omega) hsync τ (by omega)).1
      set S : Finset Q := imgSet A v Finset.univ
      have hS_eq : S.card = n - τ := by
        by_contra hne
        have hlt : S.card ≤ n - (τ + 1) := by omega
        have hle := (corankThreshold_spec A (by omega) hsync (τ + 1) (by omega)).2 v hlt
        unfold corankGap at hτ_spec
        omega
      have hS_ge2 : 2 ≤ S.card := by omega
      have hno_comp : ∀ w : List α, w.length ≤ 2 * r → ¬ IsCompWord A S w := by
        intro w hwlen hwcomp
        unfold IsCompWord at hwcomp
        have hcard' : (imgSet A (v ++ w) Finset.univ).card ≤ n - (τ + 1) := by
          rw [imgSet_append]
          change (imgSet A w S).card ≤ n - (τ + 1)
          omega
        have hle := (corankThreshold_spec A (by omega) hsync (τ + 1) (by omega)).2 (v ++ w) hcard'
        rw [List.length_append, hvlen] at hle
        unfold corankGap at hτ_spec
        omega
      -- Find `w` of length `≤ 2 * r` with `¬ (T ⊆ imgSet A w S)` in 3 cases
      have hex_w : ∃ w : List α, w.length ≤ 2 * r ∧ ¬ (T ⊆ imgSet A w S) := by
        by_cases hTS_sub : T ⊆ S
        · by_cases hTeqS : T = S
          · -- Case `T = S` (`|S| ≥ 2`): synchronization alone yields a letter `b` not fixing `S`
            have hnot_all_fix : ∃ b : α, imgSet A [b] S ≠ S := by
              by_contra hall
              push Not at hall
              have hfix_all : ∀ x : List α, imgSet A x S = S := by
                intro x
                induction x with
                | nil => exact imgSet_nil A S
                | cons b t ih => rw [imgSet_cons, hall b, ih]
              obtain ⟨ws, hws⟩ := hsync
              unfold IsSyncWord at hws
              have hle := Finset.card_le_card (imgSet_mono A ws (Finset.subset_univ S))
              rw [hfix_all ws, hws] at hle
              omega
            obtain ⟨b, hb⟩ := hnot_all_fix
            refine ⟨[b], by simp; omega, fun hsub => ?_⟩
            rw [hTeqS] at hsub
            exact hb (Finset.eq_of_subset_of_card_le hsub (card_imgSet_le A [b] S)).symm
          · -- Case `∅ ≠ T ⊂ S`: dispatch to proved unconditional `szykula_lemma2_aux`
            have hTS_ss : T ⊂ S := lt_of_le_of_ne hTS_sub hTeqS
            obtain ⟨t₀, ht₀⟩ := hT_ne
            obtain ⟨w₀, hw₀⟩ := sinkFree_avoidable A hsync hsf t₀
            have havoid_S : ∃ w₀ : List α, ¬ (T ⊆ imgSet A w₀ S) := by
              refine ⟨w₀, fun hsub => hw₀ ?_⟩
              exact imgSet_mono A w₀ (Finset.subset_univ S) (hsub ht₀)
            obtain ⟨w, hwlen, hw_disj⟩ := szykula_lemma2_aux A S T ⟨t₀, ht₀⟩ hTS_ss havoid_S
            change w.length ≤ n - T.card at hwlen
            have hwlen2r : w.length ≤ 2 * r := by omega
            refine ⟨w, hwlen2r, ?_⟩
            rcases hw_disj with hnot_sub | hcomp
            · exact hnot_sub
            · exact absurd hcomp (hno_comp w hwlen2r)
        · -- Case `¬ (T ⊆ S)`: take empty word `[]`
          exact ⟨[], by simp, by simpa [imgSet_nil] using hTS_sub⟩
      -- Compose `v ++ w ++ u` to reach corank `≥ r + 1`
      obtain ⟨w, hwlen, hwnot⟩ := hex_w
      have hvw_img : imgSet A (v ++ w) Finset.univ = imgSet A w S := imgSet_append A v w Finset.univ
      have hvwu_card : (imgSet A ((v ++ w) ++ u) Finset.univ).card ≤ n - (r + 1) := by
        rw [imgSet_append, hvw_img]
        have hlt := hmiss_drops (imgSet A w S) hwnot
        omega
      have hle_next := (corankThreshold_spec A (by omega) hsync (r + 1) (by omega)).2
        ((v ++ w) ++ u) hvwu_card
      rw [List.length_append, List.length_append, hvlen, hulen] at hle_next
      change corankThreshold A (r + 1) - corankThreshold A r ≤ _
      omega

end CernyAutomata

end SinkFreeBridge

@[expose] public section

namespace CernyAutomata

/-- **Szykuła (2018) Lemma 2 (Unconditional Pure-Kernel Proof):**
    For any finite DFA `A`, nonempty proper subset `T ⊂ S`, and witness word `w` whose image of
    `S` omits at least one member of `T` (`¬ (T ⊆ imgSet A w S)`), there exists a word `w'` of
    length at most `|Q| - |T|` whose image of `S` either omits at least one member of `T`
    (`¬ (T ⊆ imgSet A w' S)`) or strictly compresses `S`. -/
theorem szykula_lemma2 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (S T : Finset Q) (hTne : T.Nonempty) (hTS : T ⊂ S)
    (havoid : ∃ w : List α, ¬ (T ⊆ imgSet A w S)) :
    ∃ w' : List α, w'.length ≤ Fintype.card Q - T.card ∧
      (¬ (T ⊆ imgSet A w' S) ∨ IsCompWord A S w') :=
  szykula_lemma2_aux A S T hTne hTS havoid

/-- **DFA-Level Pin–Frankl Bound (All `n ≥ 1`):**
    Conditional solely on the atomic external theorems `FranklSubsetCompBound A` (Frankl 1982)
    and `PinRank3Bound A` (Pin 1981 thesis / 1983; self-contained proof in
    de Bondt 2018/2022, `arXiv:1811.11660`; `λ_3 ≤ 9` for `n ≥ 4`), every synchronizing `n`-state DFA
    satisfies `rt(A) ≤ pinFrankl n`. -/
theorem pin_frankl_dfa_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) (hPin : PinRank3Bound A) :
    HasResetThresholdAtMost A (pinFrankl (Fintype.card Q)) :=
  pin_frankl_dfa_bound_aux A hn hsync hFrankl hPin

/-- **DFA-Level Sink-Free Explicit Cubic Bound (`n ≥ 159`):**
    Directly on any synchronizing sink-free `DFA Q α` with `|Q| ≥ 159`, conditional solely on
    the single atomic external theorem `FranklSubsetCompBound A` (Frankl 1982), proves
    `rt(A) ≤ floor((8257/49923) n^3 + (1/5) n^2)`. -/
theorem as24_sinkfree_dfa_bound_ge_159 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 159 ≤ Fintype.card Q)
    (hsync : IsSynchronizing A) (hsf : IsSinkFree A)
    (hFrankl : FranklSubsetCompBound A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  let P := sinkFreeCorankProfileOfDFA A (by omega) hsync hsf hFrankl
  have hP := as24_theorem_1_2_sinkfree_ge_159 P hn
  have htot : P.totalReset = corankThreshold A (Fintype.card Q - 1) :=
    sum_corankGap_range A (by omega) hsync (Fintype.card Q - 1) le_rfl
  exact hasResetThresholdAtMost_of_corankThreshold A (by omega) hsync _ (htot ▸ hP)

/-- **Unified DFA-Level Explicit Cubic Bound Across All Synchronizing DFAs (`n ≥ 1`):**
    Combines the unshaved Frankl bound (`1 ≤ n ≤ 158`, where `(n^3 - n) / 6 ≤ as24ClosedPoly n`
    with minimum slack `2` on `4 ≤ n ≤ 158` at `n = 158`), unconditional Rystsov sink
    compression (`n ≥ 159` with a sink), and the sink-free DFA-to-profile bridge (`n ≥ 159`
    without a sink), conditional solely on the single atomic external theorem
    `FranklSubsetCompBound A` (Frankl 1982). -/
theorem as24_dfa_bound_all_n {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  by_cases h159 : 159 ≤ Fintype.card Q
  · by_cases hsink : ∃ z : Q, IsSinkState A z
    · obtain ⟨z, hz⟩ := hsink
      obtain ⟨w, hwlen, hwsync⟩ := rystsov_sink_reset_threshold_le A z hz hsync (by omega)
      have hle := rystsov_le_as24ClosedPoly (Fintype.card Q) (by omega)
      exact ⟨w, le_trans hwlen hle, hwsync⟩
    · have hsf : IsSinkFree A := fun z hz => hsink ⟨z, hz⟩
      exact as24_sinkfree_dfa_bound_ge_159 A h159 hsync hsf hFrankl
  · obtain ⟨w, hwlen, hwsync⟩ := frankl_dfa_bound_aux A hn hsync hFrankl
    have hle := frankl_le_as24ClosedPoly_small (Fintype.card Q) hn (by omega)
    exact ⟨w, le_trans hwlen hle, hwsync⟩

end CernyAutomata
