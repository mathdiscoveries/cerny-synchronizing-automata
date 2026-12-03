/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.RREFAndPowerOfTwo
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Automaton-Level Pseudo-Eulerian Reset & Strongly Connected Avoiding Bounds

Completes the DFA-to-subspace bridge via Krylov subspace chains and backward tournament
elimination, lifting the `ℚ`-RREF pivot and power-of-two complement-sum parity bounds of
`CernyAutomata.RREFAndPowerOfTwo` directly to finite DFAs:

1. `isPseudoEulerian_of_isEulerian`: every Eulerian DFA over a nonempty finite alphabet is
   pseudo-Eulerian (with uniform letter weights `1 / |Σ|`).
2. `pseudo_eulerian_reset_threshold_le` and `eulerian_reset_threshold_le`: every synchronizing
   pseudo-Eulerian (in particular Eulerian) `n`-state DFA (`n ≥ 3`) satisfies
   `rt(A) ≤ eulerianBoundPow2 n`.
3. `strongly_connected_avoiding_threshold_le`: every strongly connected synchronizing `n`-state
   DFA (`n ≥ 4`) and every state `q` satisfy `at(A, q) ≤ avoidingBound n`.
-/

@[expose] public section

namespace CernyAutomata

/-- Every Eulerian DFA over a nonempty finite alphabet is pseudo-Eulerian (uniform weights). -/
theorem isPseudoEulerian_of_isEulerian {Q α : Type*} [Fintype Q] [Fintype α] [Nonempty α]
    [DecidableEq Q] (A : DFA Q α) (h : IsEulerian A) : IsPseudoEulerian A := by
  have hc : 0 < Fintype.card α := Fintype.card_pos
  have hcq : (0 : ℚ) < (Fintype.card α : ℚ) := Nat.cast_pos.mpr hc
  have hcq_ne : (Fintype.card α : ℚ) ≠ 0 := ne_of_gt hcq
  refine ⟨fun _ => (1 : ℚ) / (Fintype.card α : ℚ), ?_, ?_, ?_⟩
  · intro _
    exact div_pos one_pos hcq
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ 1 hcq_ne]
  · intro q
    rw [← Finset.sum_mul]
    have hq : (∑ a : α, ((Finset.univ.filter (fun p : Q => A.δ p a = q)).card : ℚ)) =
        (Fintype.card α : ℚ) := by
      rw [← Nat.cast_sum]
      exact congrArg (Nat.cast : ℕ → ℚ) (h q)
    rw [hq, mul_comm, div_mul_cancel₀ 1 hcq_ne]

/-! ### Shared Helpers: Non-Bijective Letter, Backward Tournament Sum, & Krylov Chain -/

private lemma exists_non_bijective_letter {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (A : DFA (Fin n) α) (hsync : IsSynchronizing A) :
    ∃ a : α, ¬ Function.Bijective (fun q : Fin n => A.δ q a) := by
  by_contra hall
  push Not at hall
  have hbij_word : ∀ w : List α, Function.Bijective (fun q : Fin n => evalWord A q w) := by
    intro w
    induction w with
    | nil => exact Function.bijective_id
    | cons a t ih =>
      have hcomp : (fun q : Fin n => evalWord A q (a :: t)) =
          (fun q : Fin n => evalWord A q t) ∘ (fun q : Fin n => A.δ q a) := by
        funext q
        exact evalWord_cons A q a t
      rw [hcomp]
      exact ih.comp (hall a)
  obtain ⟨w, hw⟩ := hsync
  have hcard : (imgSet A w Finset.univ).card = n := by
    unfold imgSet
    rw [Finset.card_image_of_injective _ (hbij_word w).1, Finset.card_univ, Fintype.card_fin]
  unfold IsSyncWord at hw
  omega

private lemma exists_min_on_finset {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → ℕ) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hmin⟩ := ih ht
      by_cases hle : f a ≤ f m
      · refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact le_rfl
        · exact le_trans hle (hmin y hyt)
      · refine ⟨m, Finset.mem_insert_of_mem hm, fun y hy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · omega
        · exact hmin y hyt
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_insert_self _ _, fun y hy => ?_⟩
      rw [Finset.mem_singleton.mp hy]

private lemma sum_le_of_min_bound {β : Type*} [DecidableEq β]
    (s : Finset β) (f : β → ℕ) (g : ℕ → ℕ)
    (hbound : ∀ G : Finset β, G ⊆ s → G.Nonempty →
      ∀ x ∈ G, (∀ y ∈ G, f x ≤ f y) → f x ≤ g G.card) :
    ∑ x ∈ s, f x ≤ ∑ j ∈ Finset.Ico 1 (s.card + 1), g j := by
  suffices h : ∀ k : ℕ, ∀ t : Finset β, t ⊆ s → t.card = k →
      ∑ x ∈ t, f x ≤ ∑ j ∈ Finset.Ico 1 (k + 1), g j from
    h s.card s (Finset.Subset.refl s) rfl
  intro k
  induction k with
  | zero =>
    intro t _ hcard
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ k ih =>
    intro t hts hcard
    have htne : t.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hxt, hmin⟩ := exists_min_on_finset t f htne
    have hfx : f x ≤ g (k + 1) := by
      have := hbound t hts htne x hxt hmin
      rwa [hcard] at this
    have herase_sub : t.erase x ⊆ s := Finset.Subset.trans (Finset.erase_subset x t) hts
    have herase_card : (t.erase x).card = k := by
      rw [Finset.card_erase_of_mem hxt, hcard]
      omega
    have hih := ih (t.erase x) herase_sub herase_card
    have hsplit : ∑ y ∈ t, f y = f x + ∑ y ∈ t.erase x, f y :=
      (Finset.add_sum_erase t f hxt).symm
    have hico : ∑ j ∈ Finset.Ico 1 (k + 2), g j =
        (∑ j ∈ Finset.Ico 1 (k + 1), g j) + g (k + 1) :=
      Finset.sum_Ico_succ_top (by omega) g
    rw [hsplit, hico]
    omega

private def applyWord {n : ℕ} {α : Type*}
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)) :
    List α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ)
  | [] => LinearMap.id
  | a :: w => (T a).comp (applyWord T w)

private def krylovChain {n : ℕ} {α : Type*}
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (W0 : Submodule ℚ (Fin n → ℚ)) : ℕ → Submodule ℚ (Fin n → ℚ)
  | 0 => W0
  | k + 1 => krylovChain T W0 k ⊔ ⨆ a : α, (krylovChain T W0 k).map (T a)

private lemma krylovChain_mono {n : ℕ} {α : Type*}
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (W0 : Submodule ℚ (Fin n → ℚ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    krylovChain T W0 k₁ ≤ krylovChain T W0 k₂ := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0
    exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) le_sup_left

private lemma krylovChain_le_span {n : ℕ} {α : Type*}
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (W0 : Submodule ℚ (Fin n → ℚ)) (k : ℕ) :
    krylovChain T W0 k ≤
      Submodule.span ℚ
        { x : Fin n → ℚ | ∃ w : List α, ∃ v ∈ W0, w.length ≤ k ∧ x = applyWord T w v } := by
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
      change T a (applyWord T w v) ∈ Submodule.span ℚ _
      exact Submodule.subset_span ⟨a :: w, v, hv, Nat.succ_le_succ hlen, rfl⟩

private lemma krylovChain_invariant_of_eq {n : ℕ} {α : Type*}
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (W0 : Submodule ℚ (Fin n → ℚ)) (k : ℕ)
    (heq : krylovChain T W0 (k + 1) = krylovChain T W0 k) :
    ∀ w : List α, ∀ x ∈ krylovChain T W0 k, applyWord T w x ∈ krylovChain T W0 k := by
  intro w
  induction w with
  | nil =>
    intro x hx
    exact hx
  | cons a t ih =>
    intro x hx
    have htx : applyWord T t x ∈ krylovChain T W0 k := ih x hx
    have hmem : T a (applyWord T t x) ∈ krylovChain T W0 (k + 1) := by
      have hmap : T a (applyWord T t x) ∈ (krylovChain T W0 k).map (T a) :=
        Submodule.mem_map.mpr ⟨applyWord T t x, htx, rfl⟩
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem a hmap)
    change T a (applyWord T t x) ∈ krylovChain T W0 k
    rwa [heq] at hmem

private lemma krylov_dim_bound {n : ℕ} {α : Type*}
    (hn : 1 ≤ n)
    (T : α → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ))
    (W0 H : Submodule ℚ (Fin n → ℚ))
    (L : ℕ) (hL : 1 ≤ L)
    (hH_le : Module.finrank ℚ H ≤ n - 1)
    (h_in_H : ∀ w : List α, w.length < L → ∀ v ∈ W0, applyWord T w v ∈ H)
    (h_escape : ∃ w : List α, ∃ v ∈ W0, applyWord T w v ∉ H) :
    L ≤ n - Module.finrank ℚ W0 := by
  have hle_H : ∀ k : ℕ, k < L → krylovChain T W0 k ≤ H := by
    intro k hk
    refine le_trans (krylovChain_le_span T W0 k) (Submodule.span_le.mpr ?_)
    rintro x ⟨w, v, hv, hlen, rfl⟩
    exact h_in_H w (Nat.lt_of_le_of_lt hlen hk) v hv
  have hstrict : ∀ k : ℕ, k < L → krylovChain T W0 k < krylovChain T W0 (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (krylovChain_mono T W0 (Nat.le_succ k)) fun heq => ?_
    obtain ⟨w, v, hv0, hnotH⟩ := h_escape
    have hv_k : v ∈ krylovChain T W0 k := krylovChain_mono T W0 (Nat.zero_le k) hv0
    have hvw : applyWord T w v ∈ krylovChain T W0 k :=
      krylovChain_invariant_of_eq T W0 k heq.symm w v hv_k
    exact hnotH (hle_H k hk hvw)
  have hdim_step : ∀ k : ℕ, k ≤ L - 1 →
      Module.finrank ℚ W0 + k ≤ Module.finrank ℚ (krylovChain T W0 k) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [add_zero, krylovChain]
      exact le_rfl
    | succ k ih =>
      intro hk
      have hih := ih (by omega)
      have hlt : Module.finrank ℚ (krylovChain T W0 k) <
          Module.finrank ℚ (krylovChain T W0 (k + 1)) :=
        Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      omega
  have htop : Module.finrank ℚ (krylovChain T W0 (L - 1)) ≤ Module.finrank ℚ H :=
    Submodule.finrank_mono (hle_H (L - 1) (by omega))
  have hfin := hdim_step (L - 1) le_rfl
  omega

private lemma sumFunctional_charVec {n : ℕ} (S : Finset (Fin n)) :
    sumFunctional n (charVec S) = (S.card : ℚ) := by
  simp only [sumFunctional, charVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma finrank_zeroSumSubspace {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℚ (zeroSumSubspace n) = n - 1 := by
  have hcodim := finrank_inf_ker_add_one (⊤ : Submodule ℚ (Fin n → ℚ)) (sumFunctional n)
    ⟨onesVec n, trivial, by
      simp only [sumFunctional, onesVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.ne_of_gt hn⟩
  have hinf : ((⊤ : Submodule ℚ (Fin n → ℚ)) ⊓ LinearMap.ker (sumFunctional n)) =
      zeroSumSubspace n := top_inf_eq _
  rw [hinf, finrank_top, Module.finrank_pi] at hcodim
  simp only [Fintype.card_fin] at hcodim
  omega

private lemma finrank_zeroAtSubspace {n : ℕ} (q : Fin n) :
    Module.finrank ℚ (zeroAtSubspace q) = n - 1 := by
  have hcodim := finrank_inf_ker_add_one (⊤ : Submodule ℚ (Fin n → ℚ))
    (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ)
    ⟨onesVec n, trivial, by simp [onesVec]⟩
  have hinf : ((⊤ : Submodule ℚ (Fin n → ℚ)) ⊓
      LinearMap.ker (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ)) = zeroAtSubspace q := top_inf_eq _
  rw [hinf, finrank_top, Module.finrank_pi] at hcodim
  simp only [Fintype.card_fin] at hcodim
  omega

/-! ### Part 1: Pseudo-Eulerian Reset Threshold Bound (`eulerianBoundPow2 n`) -/

private def pullMap {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (a : α) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun v q := v (A.δ q a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma applyWord_pullMap_eval {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (w : List α) (v : Fin n → ℚ) (q : Fin n) :
    applyWord (pullMap A) w v q = v (evalWord A q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a t ih =>
    simp only [applyWord, LinearMap.comp_apply, pullMap, LinearMap.coe_mk, AddHom.coe_mk,
      evalWord_cons]
    exact ih (A.δ q a)

private lemma applyWord_pullMap_charVec {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (w : List α) (S : Finset (Fin n)) :
    applyWord (pullMap A) w (charVec S) = charVec (preimgSet A w S) := by
  ext q
  rw [applyWord_pullMap_eval]
  simp only [charVec, mem_preimgSet]

private lemma applyWord_pullMap_onesVec {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (w : List α) :
    applyWord (pullMap A) w (onesVec n) = onesVec n := by
  ext q
  rw [applyWord_pullMap_eval]
  rfl

private lemma pseudo_eulerian_avg_preimg {n : ℕ} {α : Type*} [Fintype α]
    (A : DFA (Fin n) α) (w : α → ℚ)
    (hbal : ∀ q : Fin n,
      (∑ a : α, ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) * w a) = 1)
    (S : Finset (Fin n)) :
    ∑ a : α, w a * ((preimgSet A [a] S).card : ℚ) = (S.card : ℚ) := by
  have hcard : ∀ a : α, ((preimgSet A [a] S).card : ℚ) =
      ∑ q ∈ S, ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) := by
    intro a
    have h1 : ((preimgSet A [a] S).card : ℚ) =
        ∑ p : Fin n, if A.δ p a ∈ S then (1 : ℚ) else 0 := by
      rw [Finset.sum_boole]
      congr 1
    have h2 : ∀ p : Fin n, (if A.δ p a ∈ S then (1 : ℚ) else 0) =
        ∑ q ∈ S, if A.δ p a = q then (1 : ℚ) else 0 := by
      intro p
      by_cases hp : A.δ p a ∈ S
      · rw [ite_eq_left hp, Finset.sum_ite_eq S (A.δ p a) (fun _ => (1 : ℚ)), ite_eq_left hp]
      · rw [ite_eq_right hp, Finset.sum_ite_eq S (A.δ p a) (fun _ => (1 : ℚ)), ite_eq_right hp]
    rw [h1]
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Finset.sum_boole]
  calc
    ∑ a : α, w a * ((preimgSet A [a] S).card : ℚ)
        = ∑ a : α, w a * ∑ q ∈ S,
            ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) := by
          refine Finset.sum_congr rfl fun a _ => by rw [hcard a]
    _ = ∑ a : α, ∑ q ∈ S,
          ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) * w a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => mul_comm _ _
    _ = ∑ q ∈ S, ∑ a : α,
          ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) * w a :=
          Finset.sum_comm
    _ = ∑ _q ∈ S, (1 : ℚ) := Finset.sum_congr rfl fun q _ => hbal q
    _ = (S.card : ℚ) := by simp

private lemma pseudo_eulerian_eq_card_of_le {n : ℕ} {α : Type*} [Fintype α]
    (A : DFA (Fin n) α) (w : α → ℚ)
    (hpos : ∀ a : α, 0 < w a) (hsum : ∑ a : α, w a = 1)
    (hbal : ∀ q : Fin n,
      (∑ a : α, ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) * w a) = 1)
    (S : Finset (Fin n)) (hle : ∀ a : α, (preimgSet A [a] S).card ≤ S.card) :
    ∀ a : α, (preimgSet A [a] S).card = S.card := by
  intro a₀
  by_contra hne
  have hlt : (preimgSet A [a₀] S).card < S.card := lt_of_le_of_ne (hle a₀) hne
  have hsum_lt : ∑ a : α, w a * ((preimgSet A [a] S).card : ℚ) <
      ∑ a : α, w a * (S.card : ℚ) := by
    refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hle a)) (le_of_lt (hpos a))
    · exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) (hpos a₀)
  rw [pseudo_eulerian_avg_preimg A w hbal S, ← Finset.sum_mul, hsum, one_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma pseudo_eulerian_eq_card_of_ge {n : ℕ} {α : Type*} [Fintype α]
    (A : DFA (Fin n) α) (w : α → ℚ)
    (hpos : ∀ a : α, 0 < w a) (hsum : ∑ a : α, w a = 1)
    (hbal : ∀ q : Fin n,
      (∑ a : α, ((Finset.univ.filter (fun p : Fin n => A.δ p a = q)).card : ℚ) * w a) = 1)
    (S : Finset (Fin n)) (hge : ∀ a : α, S.card ≤ (preimgSet A [a] S).card) :
    ∀ a : α, (preimgSet A [a] S).card = S.card := by
  intro a₀
  by_contra hne
  have hlt : S.card < (preimgSet A [a₀] S).card := lt_of_le_of_ne (hge a₀) (Ne.symm hne)
  have hsum_lt : ∑ a : α, w a * (S.card : ℚ) <
      ∑ a : α, w a * ((preimgSet A [a] S).card : ℚ) := by
    refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hge a)) (le_of_lt (hpos a))
    · exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hlt) (hpos a₀)
  rw [pseudo_eulerian_avg_preimg A w hbal S, ← Finset.sum_mul, hsum, one_mul] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma pseudo_eulerian_no_ext_word_eq_card {n : ℕ} {α : Type*} [Fintype α]
    (A : DFA (Fin n) α) (hpe : IsPseudoEulerian A) (S : Finset (Fin n)) (k : ℕ)
    (hno : ∀ u : List α, u.length ≤ k → (preimgSet A u S).card ≤ S.card) :
    ∀ u : List α, u.length ≤ k → (preimgSet A u S).card = S.card := by
  obtain ⟨w, hpos, hsum, hbal⟩ := hpe
  induction k with
  | zero =>
    intro u hu
    cases u with
    | nil => simp
    | cons _ _ => simp at hu
  | succ k ih =>
    intro u hu
    cases u with
    | nil => simp
    | cons a t =>
      have htlen : t.length ≤ k := by simp at hu; omega
      have htcard : (preimgSet A t S).card = S.card :=
        ih (fun v hv => hno v (Nat.le_succ_of_le hv)) t htlen
      have hle_all : ∀ b : α, (preimgSet A [b] (preimgSet A t S)).card ≤ (preimgSet A t S).card := by
        intro b
        rw [← preimgSet_cons, htcard]
        exact hno (b :: t) (by simp; omega)
      have heq := pseudo_eulerian_eq_card_of_le A w hpos hsum hbal (preimgSet A t S) hle_all a
      rw [preimgSet_cons, heq, htcard]

private lemma pseudo_eulerian_strongly_connected {n : ℕ} {α : Type*} [Fintype α]
    (hn : 1 ≤ n) (A : DFA (Fin n) α) (hpe : IsPseudoEulerian A) (hsync : IsSynchronizing A) :
    IsStronglyConnected A := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w_s, hw_s⟩ := hsync
  obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w_s).mp hw_s
  obtain ⟨wt, hpos, hsum, hbal⟩ := hpe
  classical
  let R : Finset (Fin n) := Finset.univ.filter (fun q : Fin n => ∃ u : List α, evalWord A t u = q)
  have htR : t ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ t, [], rfl⟩
  have hsub_all : ∀ a : α, R ⊆ preimgSet A [a] R := by
    intro a q hq
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hq).2
    rw [mem_preimgSet, evalWord_singleton]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, u ++ [a], ?_⟩
    rw [evalWord_append, hu, evalWord_singleton]
  have hpre_eq : ∀ a : α, preimgSet A [a] R = R := by
    intro a
    have hcard := pseudo_eulerian_eq_card_of_ge A wt hpos hsum hbal R
      (fun b => Finset.card_le_card (hsub_all b)) a
    exact (Finset.eq_of_subset_of_card_le (hsub_all a) hcard.le).symm
  have hpre_word : ∀ u : List α, preimgSet A u R = R := by
    intro u
    induction u with
    | nil => simp
    | cons a u' ih => rw [preimgSet_cons, ih, hpre_eq a]
  have hRuniv : R = Finset.univ := by
    have hwsR : preimgSet A w_s R = Finset.univ := by
      ext q
      simp [mem_preimgSet, ht q, htR]
    rw [← hpre_word w_s, hwsR]
  intro p q
  have hqR : q ∈ R := by rw [hRuniv]; exact Finset.mem_univ q
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hqR).2
  refine ⟨w_s ++ u, ?_⟩
  rw [evalWord_append, ht p, hu]

private lemma exists_extWord_of_sc_sync {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A)
    (S : Finset (Fin n)) (hSne : S.Nonempty) (hSlt : S.card < n) :
    ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsExtWord A S w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w_s, hw_s⟩ := hsync
  obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w_s).mp hw_s
  obtain ⟨s, hs⟩ := hSne
  obtain ⟨u, hu⟩ := hsc t s
  refine ⟨(w_s ++ u).length, w_s ++ u, rfl, ?_⟩
  unfold IsExtWord
  have hpre : preimgSet A (w_s ++ u) S = Finset.univ := by
    ext q
    simp only [mem_preimgSet, Finset.mem_univ, iff_true, evalWord_append, ht q, hu]
    exact hs
  rw [hpre, Finset.card_univ, Fintype.card_fin]
  exact hSlt

private noncomputable def extLen {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (S : Finset (Fin n)) : ℕ :=
  open Classical in
  if h : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsExtWord A S w then
    Nat.find h
  else 0

private lemma extLen_spec {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (S : Finset (Fin n))
    (hex : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsExtWord A S w) :
    (∃ w : List α, w.length = extLen A S ∧ IsExtWord A S w) ∧
    (∀ w : List α, w.length < extLen A S → ¬ IsExtWord A S w) := by
  classical
  have heq : extLen A S = Nat.find hex := dite_eq_left hex
  rw [heq]
  refine ⟨Nat.find_spec hex, fun w hw hext => Nat.find_min hex hw ⟨w, rfl, hext⟩⟩

private lemma extLen_pos {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (S : Finset (Fin n))
    (hex : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsExtWord A S w) :
    1 ≤ extLen A S := by
  obtain ⟨w, hwlen, hwe⟩ := (extLen_spec A S hex).1
  cases w with
  | nil =>
    unfold IsExtWord at hwe
    simp at hwe
  | cons _ _ =>
    simp at hwlen
    omega

private lemma build_ext_chain {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ n → n - S.card = k →
      ∃ (chain : List (Finset (Fin n))) (w : List α),
        preimgSet A w S = Finset.univ ∧
        (∀ T ∈ chain, S.card ≤ T.card ∧ T.card < n) ∧
        chain.Pairwise (fun X Y => X.card < Y.card) ∧
        w.length = (chain.map (extLen A)).sum := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hS2 hSn hk
    by_cases hfull : S.card = n
    · refine ⟨[], [], ?_, ?_, List.Pairwise.nil, rfl⟩
      · have hSu : S = Finset.univ :=
          Finset.eq_univ_of_card S (by simpa [Fintype.card_fin] using hfull)
        simp [hSu]
      · intro T hT; cases hT
    · have hSlt : S.card < n := lt_of_le_of_ne hSn hfull
      have hex := exists_extWord_of_sc_sync (by omega) A hsc hsync S
        (Finset.card_pos.mp (by omega)) hSlt
      obtain ⟨u, hulen, huext⟩ := (extLen_spec A S hex).1
      set S' := preimgSet A u S
      have hS'gt : S.card < S'.card := huext
      have hS'le : S'.card ≤ n := by
        simpa [Fintype.card_fin] using Finset.card_le_univ S'
      obtain ⟨chain', w', hw'pre, hchain'b, hchain'pw, hw'len⟩ :=
        ih (n - S'.card) (by omega) S' (by omega) hS'le rfl
      refine ⟨S :: chain', w' ++ u, ?_, ?_, ?_, ?_⟩
      · rw [preimgSet_append, hw'pre]
      · intro T hT
        rcases List.mem_cons.mp hT with rfl | hT'
        · exact ⟨le_rfl, hSlt⟩
        · have hb := hchain'b T hT'
          exact ⟨by omega, hb.2⟩
      · refine List.pairwise_cons.mpr ⟨fun T hT' => ?_, hchain'pw⟩
        have hb := hchain'b T hT'
        omega
      · simp only [List.length_append, List.map_cons, List.sum_cons, hw'len, hulen]
        omega

private lemma pseudo_eulerian_krylov_step {n : ℕ} {α : Type*} [Fintype α]
    (hn : 3 ≤ n) (A : DFA (Fin n) α) (hpe : IsPseudoEulerian A) (hsync : IsSynchronizing A)
    (G : Finset (Finset (Fin n))) (_hGne : G.Nonempty)
    (hGprop : ∀ S ∈ G, S.Nonempty ∧ S ≠ Finset.univ)
    (S₀ : Finset (Fin n)) (hS₀ : S₀ ∈ G)
    (hmin : ∀ T ∈ G, extLen A S₀ ≤ extLen A T) :
    extLen A S₀ ≤ n -
      Module.finrank ℚ
        (Submodule.span ℚ
          ((insert (onesVec n) (G.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
          ⊓ zeroSumSubspace n : Submodule ℚ (Fin n → ℚ)) := by
  have hsc := pseudo_eulerian_strongly_connected (by omega) A hpe hsync
  have hS₀lt : S₀.card < n := by
    have hle : S₀.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S₀
    refine lt_of_le_of_ne hle fun heq => (hGprop S₀ hS₀).2 ?_
    exact Finset.eq_univ_of_card S₀ (by simpa [Fintype.card_fin] using heq)
  have hex₀ := exists_extWord_of_sc_sync (by omega) A hsc hsync S₀ (hGprop S₀ hS₀).1 hS₀lt
  have hLpos : 1 ≤ extLen A S₀ := extLen_pos A S₀ hex₀
  let W0 : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ
      ((insert (onesVec n) (G.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
      ⊓ zeroSumSubspace n
  refine krylov_dim_bound (by omega) (pullMap A) W0 (zeroSumSubspace n) (extLen A S₀) hLpos
    (by rw [finrank_zeroSumSubspace (by omega)]) ?_ ?_
  · intro u hu v hv
    let Ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
      (sumFunctional n).comp (applyWord (pullMap A) u) - sumFunctional n
    have hspan_le : Submodule.span ℚ
        ((insert (onesVec n) (G.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) ≤
        LinearMap.ker Ψ := by
      refine Submodule.span_le.mpr ?_
      intro g hg
      change Ψ g = 0
      simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, sub_eq_zero]
      have hg' : g ∈ (insert (onesVec n) (G.image charVec) : Finset (Fin n → ℚ)) := hg
      rcases Finset.mem_insert.mp hg' with rfl | hmem
      · rw [applyWord_pullMap_onesVec]
      · rcases Finset.mem_image.mp hmem with ⟨T, hTG, rfl⟩
        rw [applyWord_pullMap_charVec, sumFunctional_charVec, sumFunctional_charVec]
        have hTlt : T.card < n := by
          have hle : T.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T
          refine lt_of_le_of_ne hle fun heq => (hGprop T hTG).2 ?_
          exact Finset.eq_univ_of_card T (by simpa [Fintype.card_fin] using heq)
        have hexT := exists_extWord_of_sc_sync (by omega) A hsc hsync T (hGprop T hTG).1 hTlt
        have hno : ∀ u' : List α, u'.length ≤ extLen A S₀ - 1 → (preimgSet A u' T).card ≤ T.card := by
          intro u' hu'
          have hltT : u'.length < extLen A T := lt_of_le_of_lt hu' (by have := hmin T hTG; omega)
          have hnot := (extLen_spec A T hexT).2 u' hltT
          unfold IsExtWord at hnot
          omega
        have heq := pseudo_eulerian_no_ext_word_eq_card A hpe T (extLen A S₀ - 1) hno u (by omega)
        rw [heq]
    have hΨ0 : Ψ v = 0 := hspan_le hv.1
    have hv0 : sumFunctional n v = 0 := hv.2
    change sumFunctional n (applyWord (pullMap A) u v) = 0
    simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, hv0, sub_zero] at hΨ0
    exact hΨ0
  · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w_s, hw_s⟩ := hsync
    obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w_s).mp hw_s
    let v : Fin n → ℚ := charVec S₀ - ((S₀.card : ℚ) / (n : ℚ)) • onesVec n
    have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hsum_ones : sumFunctional n (onesVec n) = (n : ℚ) := by
      simp only [sumFunctional, onesVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hvW0 : v ∈ W0 := by
      refine ⟨?_, ?_⟩
      · refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)
        · exact Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image_of_mem charVec hS₀)))
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      · change sumFunctional n v = 0
        simp only [v, map_sub, map_smul, sumFunctional_charVec, hsum_ones, smul_eq_mul]
        rw [div_mul_cancel₀ _ hn_ne, sub_self]
    refine ⟨w_s, v, hvW0, ?_⟩
    change sumFunctional n (applyWord (pullMap A) w_s v) ≠ 0
    simp only [v, map_sub, map_smul, applyWord_pullMap_charVec, applyWord_pullMap_onesVec,
      sumFunctional_charVec, hsum_ones, smul_eq_mul, div_mul_cancel₀ _ hn_ne]
    by_cases htS₀ : t ∈ S₀
    · have hpre : preimgSet A w_s S₀ = Finset.univ := by
        ext q; simp [mem_preimgSet, ht q, htS₀]
      rw [hpre, Finset.card_univ, Fintype.card_fin]
      have hltq : (S₀.card : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hS₀lt
      linarith
    · have hpre : preimgSet A w_s S₀ = ∅ := by
        ext q; simp [mem_preimgSet, ht q, htS₀]
      rw [hpre, Finset.card_empty, Nat.cast_zero]
      have hposq : (0 : ℚ) < (S₀.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hGprop S₀ hS₀).1)
      linarith

/-- **Automaton-Level Pseudo-Eulerian Reset Threshold Bound:**
    Every synchronizing pseudo-Eulerian `n`-state DFA (`n ≥ 3`) satisfies
    `rt(A) ≤ eulerianBoundPow2 n`, incorporating both the `ℚ`-RREF pivot sharpening and the
    `-1` complement-sum parity sharpening at every power of two `n = 2^m ≥ 4`. -/
theorem pseudo_eulerian_reset_threshold_le {n : ℕ} {α : Type*} [Fintype α]
    (hn : 3 ≤ n) (A : DFA (Fin n) α)
    (hpe : IsPseudoEulerian A) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (eulerianBoundPow2 n) := by
  have hsc := pseudo_eulerian_strongly_connected (by omega) A hpe hsync
  obtain ⟨a₀, ha₀_nbij⟩ := exists_non_bijective_letter (by omega) A hsync
  have ha₀_ninj : ¬ Function.Injective (fun q : Fin n => A.δ q a₀) := by
    intro hinj
    exact ha₀_nbij ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  unfold Function.Injective at ha₀_ninj
  push Not at ha₀_ninj
  obtain ⟨p₁, p₂, hp_eq, hp_ne⟩ := ha₀_ninj
  set q₀ := A.δ p₁ a₀
  set T₁ := preimgSet A [a₀] {q₀}
  have hp₁T : p₁ ∈ T₁ := by simp [T₁, mem_preimgSet, q₀]
  have hp₂T : p₂ ∈ T₁ := by simp [T₁, mem_preimgSet, q₀, hp_eq]
  have hT₁2 : 2 ≤ T₁.card := by
    have hsub : ({p₁, p₂} : Finset (Fin n)) ⊆ T₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hp₁T
      · rw [Finset.mem_singleton.mp hx2]; exact hp₂T
    calc 2 = ({p₁, p₂} : Finset (Fin n)).card := (Finset.card_pair hp_ne).symm
      _ ≤ T₁.card := Finset.card_le_card hsub
  have hT₁le : T₁.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T₁
  obtain ⟨chain, w_ch, hw_pre, hch_bounds, hch_pw, hw_len⟩ :=
    build_ext_chain (by omega) A hsc hsync (n - T₁.card) T₁ hT₁2 hT₁le rfl
  have hsync_word : IsSyncWord A (w_ch ++ [a₀]) := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [isSyncWord_iff_exists_unique_target]
    refine ⟨q₀, fun q => ?_⟩
    have hq_mem : q ∈ preimgSet A (w_ch ++ [a₀]) {q₀} := by
      rw [preimgSet_append, hw_pre]
      exact Finset.mem_univ q
    simpa [mem_preimgSet] using hq_mem
  have hnodup : chain.Nodup :=
    hch_pw.imp (fun {X Y} hlt heq => by rw [heq] at hlt; exact lt_irrefl _ hlt)
  set ℱ : Finset (Finset (Fin n)) := chain.toFinset
  have hlen_eq : (w_ch ++ [a₀]).length = 1 + ∑ S ∈ ℱ, extLen A S := by
    rw [List.length_append, List.length_singleton, hw_len, ← List.sum_toFinset (extLen A) hnodup,
      add_comm]
  have hℱ_sizes : ∀ S ∈ ℱ, 2 ≤ S.card ∧ S.card < n := by
    intro S hS
    have hmem : S ∈ chain := List.mem_toFinset.mp hS
    have hb := hch_bounds S hmem
    exact ⟨by omega, hb.2⟩
  have hℱ_prop : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ := by
    intro S hS
    have hs := hℱ_sizes S hS
    refine ⟨Finset.card_pos.mp (by omega), fun heq => ?_⟩
    have := hs.2
    rw [heq, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hℱ_inj : Set.InjOn Finset.card (ℱ : Set (Finset (Fin n))) := by
    intro X hX Y hY hcard_eq
    have hXc : X ∈ chain := List.mem_toFinset.mp hX
    have hYc : Y ∈ chain := List.mem_toFinset.mp hY
    by_contra hne
    rcases List.pairwise_iff_getElem.mp hch_pw with hpw_get
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hXc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hYc
    rcases lt_trichotomy i j with hij | rfl | hji
    · have := hpw_get i j hi hj hij; omega
    · exact hne rfl
    · have := hpw_get j i hj hi hji; omega
  have hℱ_card_le : ℱ.card ≤ n - 2 := by
    have hsub : ℱ.image Finset.card ⊆ Finset.Ico 2 n := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨S, hS, rfl⟩
      exact Finset.mem_Ico.mpr (hℱ_sizes S hS)
    calc ℱ.card = (ℱ.image Finset.card).card := (Finset.card_image_of_injOn hℱ_inj).symm
      _ ≤ (Finset.Ico 2 n).card := Finset.card_le_card hsub
      _ = n - 2 := Nat.card_Ico 2 n
  have hmin_cor2A : ∀ G : Finset (Finset (Fin n)), G ⊆ ℱ → G.Nonempty →
      ∀ S₀ ∈ G, (∀ T ∈ G, extLen A S₀ ≤ extLen A T) →
        extLen A S₀ ≤ n - Nat.log 2 (G.card + 1) := by
    intro G hGsub hGne S₀ hS₀ hmin
    have hGprop : ∀ S ∈ G, S.Nonempty ∧ S ≠ Finset.univ := fun S hS => hℱ_prop S (hGsub hS)
    have hkry := pseudo_eulerian_krylov_step hn A hpe hsync G hGne hGprop S₀ hS₀ hmin
    have hdim := cor2A_dim_norm0_ge (by omega) G hGprop
    omega
  refine ⟨w_ch ++ [a₀], ?_, hsync_word⟩
  rw [hlen_eq]
  unfold eulerianBoundPow2
  split_ifs with hpow
  · obtain ⟨m, hm, rfl⟩ := (isPow2Ge4_iff n).mp hpow
    have hpow_ge4 : 4 ≤ 2 ^ m := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    have hlog_sub : Nat.log 2 (2 ^ m - 1) = m - 1 := by
      have hm1 : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
      have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ, mul_comm]
      refine Nat.log_eq_of_pow_le_of_lt_pow (by omega) ?_
      have : (m - 1) + 1 = m := by omega
      rw [this]
      omega
    have hsum_full := eulerianBound_eq_sum (2 ^ m) hn
    have htop_split : ∑ j ∈ Finset.Ico 1 (2 ^ m - 1), (2 ^ m - Nat.log 2 (j + 1)) =
        (∑ j ∈ Finset.Ico 1 (2 ^ m - 2), (2 ^ m - Nat.log 2 (j + 1))) +
          (2 ^ m - Nat.log 2 (2 ^ m - 1)) := by
      have hrew : 2 ^ m - 1 = (2 ^ m - 2) + 1 := by omega
      have harg : (2 ^ m - 2) + 1 = 2 ^ m - 1 := by omega
      conv_lhs => rw [hrew]
      rw [Finset.sum_Ico_succ_top (by omega), harg]
    have hmlt : m ≤ 2 ^ m := by
      have := Nat.log_le_self 2 (2 ^ m - 1)
      omega
    by_cases hcard_eq : ℱ.card = 2 ^ m - 2
    · have hℱne : ℱ.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨S₀, hS₀, hmin⟩ := exists_min_on_finset ℱ (extLen A) hℱne
      have hkry_top := pseudo_eulerian_krylov_step hn A hpe hsync ℱ hℱne hℱ_prop S₀ hS₀ hmin
      have hpar := pow2_complement_sum_parity_sharpening m hm ℱ hcard_eq hℱ_sizes hℱ_inj
      have hS₀_le : extLen A S₀ ≤ 2 ^ m - m := by omega
      have herase_card : (ℱ.erase S₀).card = 2 ^ m - 3 := by
        rw [Finset.card_erase_of_mem hS₀, hcard_eq]
        omega
      have herase_sum : ∑ S ∈ ℱ.erase S₀, extLen A S ≤
          ∑ j ∈ Finset.Ico 1 (2 ^ m - 2), (2 ^ m - Nat.log 2 (j + 1)) := by
        have h := sum_le_of_min_bound (ℱ.erase S₀) (extLen A) (fun j => 2 ^ m - Nat.log 2 (j + 1))
          (fun G hGsub hGne x hx hm' =>
            hmin_cor2A G (Finset.Subset.trans hGsub (Finset.erase_subset S₀ ℱ)) hGne x hx hm')
        rwa [herase_card, show 2 ^ m - 3 + 1 = 2 ^ m - 2 by omega] at h
      have hsplit : ∑ S ∈ ℱ, extLen A S = extLen A S₀ + ∑ S ∈ ℱ.erase S₀, extLen A S :=
        (Finset.add_sum_erase ℱ (extLen A) hS₀).symm
      rw [hsplit]
      rw [htop_split, hlog_sub] at hsum_full
      omega
    · have hcard_lt : ℱ.card + 1 ≤ 2 ^ m - 2 := by omega
      have hsum_le : ∑ S ∈ ℱ, extLen A S ≤
          ∑ j ∈ Finset.Ico 1 (2 ^ m - 2), (2 ^ m - Nat.log 2 (j + 1)) := by
        refine le_trans (sum_le_of_min_bound ℱ (extLen A) (fun j => 2 ^ m - Nat.log 2 (j + 1))
          hmin_cor2A) ?_
        exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right hcard_lt)
      rw [htop_split, hlog_sub] at hsum_full
      omega
  · have hsum_le : ∑ S ∈ ℱ, extLen A S ≤
        ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) := by
      refine le_trans (sum_le_of_min_bound ℱ (extLen A) (fun j => n - Nat.log 2 (j + 1))
        hmin_cor2A) ?_
      exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
    have hsum_full := eulerianBound_eq_sum n hn
    omega

/-- **Automaton-Level Eulerian Reset Threshold Bound:**
    Immediate specialization of `pseudo_eulerian_reset_threshold_le` to Eulerian DFAs over any
    nonempty finite alphabet (`n ≥ 3`). -/
theorem eulerian_reset_threshold_le {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (hn : 3 ≤ n) (A : DFA (Fin n) α) (heul : IsEulerian A) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (eulerianBoundPow2 n) :=
  pseudo_eulerian_reset_threshold_le hn A (isPseudoEulerian_of_isEulerian A heul) hsync

/-! ### Part 2: Strongly Connected Avoiding-Word Bound (`avoidingBound n`) -/

private def pushMap {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (a : α) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun v y := ∑ x : Fin n, if A.δ x a = y then v x else 0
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

private lemma applyWord_pushMap_eval {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (u : List α) (v : Fin n → ℚ) (y : Fin n) :
    applyWord (pushMap A) u v y =
      ∑ x : Fin n, if evalWord A x u.reverse = y then v x else 0 := by
  induction u generalizing y with
  | nil =>
    simp only [applyWord, LinearMap.id_apply]
    have hsum : (∑ x : Fin n, if evalWord A x [].reverse = y then v x else 0) =
        ∑ x : Fin n, if x = y then v x else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = y
      · subst hx; simp [evalWord]
      · simp [evalWord, hx]
    rw [hsum, Fintype.sum_ite_eq' y v]
  | cons a t ih =>
    simp only [applyWord, LinearMap.comp_apply, pushMap, LinearMap.coe_mk, AddHom.coe_mk,
      List.reverse_cons, evalWord_append, evalWord_singleton]
    simp_rw [ih]
    have hinner : ∀ z : Fin n,
        (if A.δ z a = y then ∑ x : Fin n, if evalWord A x t.reverse = z then v x else 0 else 0) =
        ∑ x : Fin n, if A.δ z a = y then (if evalWord A x t.reverse = z then v x else 0) else 0 := by
      intro z
      split_ifs <;> simp
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hstep : (∑ z : Fin n,
        if A.δ z a = y then (if evalWord A x t.reverse = z then v x else 0) else 0) =
        ∑ z : Fin n,
          if evalWord A x t.reverse = z then (if A.δ z a = y then v x else 0) else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> rfl
    rw [hstep, Fintype.sum_ite_eq (evalWord A x t.reverse) (fun z => if A.δ z a = y then v x else 0)]

private lemma applyWord_pushMap_charVec_of_no_comp {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (u : List α) (S : Finset (Fin n))
    (hcard : (imgSet A u.reverse S).card = S.card) :
    applyWord (pushMap A) u (charVec S) = charVec (imgSet A u.reverse S) := by
  have hinj : Set.InjOn (fun x : Fin n => evalWord A x u.reverse) S :=
    Finset.injOn_of_card_image_eq hcard
  ext y
  rw [applyWord_pushMap_eval]
  by_cases hy : y ∈ imgSet A u.reverse S
  · rw [charVec, ite_eq_left hy]
    obtain ⟨x₀, hx₀S, hx₀y⟩ := mem_imgSet.mp hy
    have hsum : (∑ x : Fin n, if evalWord A x u.reverse = y then charVec S x else 0) =
        ∑ x : Fin n, if x = x₀ then (1 : ℚ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxx₀ : x = x₀
      · subst hxx₀
        simp [hx₀y, charVec, hx₀S]
      · rw [ite_eq_right hxx₀]
        by_cases hxS : x ∈ S
        · have hne : evalWord A x u.reverse ≠ y := by
            intro heq
            exact hxx₀ (hinj hxS hx₀S (heq.trans hx₀y.symm))
          rw [ite_eq_right hne]
        · simp [charVec, hxS]
    rw [hsum, Fintype.sum_ite_eq' x₀ (fun _ => (1 : ℚ))]
  · rw [charVec, ite_eq_right hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxS : x ∈ S
    · have hne : evalWord A x u.reverse ≠ y := fun heq => hy (mem_imgSet.mpr ⟨x, hxS, heq⟩)
      rw [ite_eq_right hne]
    · simp [charVec, hxS]

private lemma applyWord_pushMap_sync_to {n : ℕ} {α : Type*} (A : DFA (Fin n) α)
    (w_q : List α) (q : Fin n) (hw_q : ∀ x : Fin n, evalWord A x w_q = q)
    (S : Finset (Fin n)) (y : Fin n) :
    applyWord (pushMap A) w_q.reverse (charVec S) y = if q = y then (S.card : ℚ) else 0 := by
  rw [applyWord_pushMap_eval, List.reverse_reverse]
  simp_rw [hw_q]
  by_cases hqy : q = y
  · rw [ite_eq_left hqy]
    subst hqy
    simp only [↓reduceIte]
    simpa [sumFunctional] using sumFunctional_charVec S
  · rw [ite_eq_right hqy]
    simp [hqy]

private lemma exists_escape_letter {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (q : Fin n) :
    ∃ b : α, A.δ q b ≠ q := by
  have hother : ∃ q' : Fin n, q' ≠ q := by
    by_cases hq0 : q.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have hval : (1 : ℕ) = q.val := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
      have hval : (0 : ℕ) = q.val := congrArg Fin.val h
      omega
  obtain ⟨q', hq'ne⟩ := hother
  obtain ⟨w, hw⟩ := hsc q q'
  induction w with
  | nil =>
    simp [evalWord] at hw
    exact absurd hw.symm hq'ne
  | cons a t ih =>
    by_cases ha : A.δ q a = q
    · rw [evalWord_cons, ha] at hw
      exact ih hw
    · exact ⟨a, ha⟩

private def IsAvoidOrComp {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (q : Fin n)
    (S : Finset (Fin n)) (w : List α) : Prop :=
  q ∉ imgSet A w S ∨ (imgSet A w S).card < S.card

private lemma exists_avoidOrComp {n : ℕ} {α : Type*} (hn : 1 ≤ n)
    (A : DFA (Fin n) α) (hsync : IsSynchronizing A) (q : Fin n)
    (S : Finset (Fin n)) (hS2 : 2 ≤ S.card) :
    ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsAvoidOrComp A q S w := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨w, hw⟩ := hsync
  obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w).mp hw
  refine ⟨w.length, w, rfl, Or.inr ?_⟩
  have hsub : imgSet A w S ⊆ {t} := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_imgSet.mp hy
    simp [ht x]
  have hle : (imgSet A w S).card ≤ 1 := by
    simpa using Finset.card_le_card hsub
  omega

private noncomputable def acLen {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (q : Fin n)
    (S : Finset (Fin n)) : ℕ :=
  open Classical in
  if h : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsAvoidOrComp A q S w then
    Nat.find h
  else 0

private lemma acLen_spec {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (q : Fin n)
    (S : Finset (Fin n))
    (hex : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsAvoidOrComp A q S w) :
    (∃ w : List α, w.length = acLen A q S ∧ IsAvoidOrComp A q S w) ∧
    (∀ w : List α, w.length < acLen A q S → ¬ IsAvoidOrComp A q S w) := by
  classical
  have heq : acLen A q S = Nat.find hex := dite_eq_left hex
  rw [heq]
  refine ⟨Nat.find_spec hex, fun w hw hac => Nat.find_min hex hw ⟨w, rfl, hac⟩⟩

private lemma acLen_pos {n : ℕ} {α : Type*} (A : DFA (Fin n) α) (q : Fin n)
    (S : Finset (Fin n)) (hq : q ∈ S)
    (hex : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ IsAvoidOrComp A q S w) :
    1 ≤ acLen A q S := by
  obtain ⟨w, hwlen, hwac⟩ := (acLen_spec A q S hex).1
  cases w with
  | nil =>
    rcases hwac with hnot | hlt
    · simp [hq] at hnot
    · simp at hlt
  | cons _ _ =>
    simp at hwlen
    omega

private lemma build_ac_chain {n : ℕ} {α : Type*} (hn : 2 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A) (q : Fin n) :
    ∀ k : ℕ, ∀ S : Finset (Fin n), q ∈ S → 2 ≤ S.card → S.card = k →
      ∃ (chain : List (Finset (Fin n))) (w : List α),
        q ∉ imgSet A w S ∧
        (∀ T ∈ chain, q ∈ T ∧ 2 ≤ T.card ∧ T.card ≤ S.card) ∧
        chain.Pairwise (fun X Y => Y.card < X.card) ∧
        w.length ≤ (chain.map (acLen A q)).sum + 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S hqS hS2 hk
    have hex := exists_avoidOrComp (by omega) A hsync q S hS2
    obtain ⟨u, hulen, huac⟩ := (acLen_spec A q S hex).1
    set S' := imgSet A u S
    by_cases hq' : q ∉ S'
    · refine ⟨[S], u, hq', ?_, List.pairwise_singleton _ _, ?_⟩
      · intro T hT
        rw [List.mem_singleton.mp hT]
        exact ⟨hqS, hS2, le_rfl⟩
      · simp [hulen]
    · push Not at hq'
      have hS'lt : S'.card < S.card := huac.resolve_left (fun h => h hq')
      by_cases hS'1 : S'.card = 1
      · obtain ⟨b, hb⟩ := exists_escape_letter hn A hsc q
        have hS'eq : S' = {q} := by
          obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hS'1
          have hqy : q = y := Finset.mem_singleton.mp (hy ▸ hq')
          rw [hy, hqy]
        refine ⟨[S], u ++ [b], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
        · rw [imgSet_append]
          change q ∉ imgSet A [b] S'
          rw [hS'eq]
          intro hm
          obtain ⟨x, hx, hxq⟩ := mem_imgSet.mp hm
          rw [Finset.mem_singleton.mp hx, evalWord_singleton] at hxq
          exact hb hxq
        · intro T hT
          rw [List.mem_singleton.mp hT]
          exact ⟨hqS, hS2, le_rfl⟩
        · simp [hulen]
      · have hS'pos : 1 ≤ S'.card := Finset.card_pos.mpr ⟨q, hq'⟩
        have hS'2 : 2 ≤ S'.card := by omega
        obtain ⟨chain', w', hw'av, hch'b, hch'pw, hw'len⟩ :=
          ih S'.card (by omega) S' hq' hS'2 rfl
        refine ⟨S :: chain', u ++ w', ?_, ?_, ?_, ?_⟩
        · rw [imgSet_append]
          exact hw'av
        · intro T hT
          rcases List.mem_cons.mp hT with rfl | hT'
          · exact ⟨hqS, hS2, le_rfl⟩
          · have hb := hch'b T hT'
            exact ⟨hb.1, hb.2.1, by omega⟩
        · refine List.pairwise_cons.mpr ⟨fun T hT' => ?_, hch'pw⟩
          have hb := hch'b T hT'
          omega
        · simp only [List.length_append, List.map_cons, List.sum_cons, hulen]
          omega

private lemma ac_krylov_single {n : ℕ} {α : Type*} (hn : 4 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A)
    (q : Fin n) (S : Finset (Fin n)) (hqS : q ∈ S) (hS2 : 2 ≤ S.card) :
    acLen A q S ≤ n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hex := exists_avoidOrComp (by omega) A hsync q S hS2
  have hLpos : 1 ≤ acLen A q S := acLen_pos A q S hqS hex
  let φ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    (S.card : ℚ) • (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ) - sumFunctional n
  let H : Submodule ℚ (Fin n → ℚ) := LinearMap.ker φ
  have hφ_ne : ∃ v ∈ (⊤ : Submodule ℚ (Fin n → ℚ)), φ v ≠ 0 := by
    refine ⟨charVec {q}, trivial, ?_⟩
    simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      sumFunctional_charVec, Finset.card_singleton, Nat.cast_one, charVec,
      Finset.mem_singleton_self, ↓reduceIte, smul_eq_mul, mul_one]
    have h2q : (2 : ℚ) ≤ (S.card : ℚ) := Nat.cast_le.mpr hS2
    linarith
  have hH_dim : Module.finrank ℚ H = n - 1 := by
    have hcodim := finrank_inf_ker_add_one (⊤ : Submodule ℚ (Fin n → ℚ)) φ hφ_ne
    have hinf : ((⊤ : Submodule ℚ (Fin n → ℚ)) ⊓ LinearMap.ker φ) = H := top_inf_eq _
    rw [hinf, finrank_top, Module.finrank_pi] at hcodim
    simp only [Fintype.card_fin] at hcodim
    omega
  let W0 : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ ({charVec S} : Set (Fin n → ℚ))
  have hW0_pos : 1 ≤ Module.finrank ℚ W0 := by
    have h1 : Module.finrank ℚ W0 = 1 :=
      finrank_span_singleton (charVec_ne_zero_of_nonempty ⟨q, hqS⟩)
    omega
  have hkry : acLen A q S ≤ n - Module.finrank ℚ W0 := by
    refine krylov_dim_bound (by omega) (pushMap A) W0 H (acLen A q S) hLpos (by rw [hH_dim]) ?_ ?_
    · intro u hu v hv
      have hspan_le : W0 ≤ LinearMap.ker (φ.comp (applyWord (pushMap A) u)) := by
        refine Submodule.span_le.mpr ?_
        intro g hg
        rw [Set.mem_singleton_iff.mp hg]
        change φ (applyWord (pushMap A) u (charVec S)) = 0
        have hnot := (acLen_spec A q S hex).2 u.reverse (by simpa using hu)
        have hq_img : q ∈ imgSet A u.reverse S := by
          by_contra hq_not
          exact hnot (Or.inl hq_not)
        have hcard_eq : (imgSet A u.reverse S).card = S.card := by
          have hle := card_imgSet_le A u.reverse S
          have hnotlt : ¬ (imgSet A u.reverse S).card < S.card := fun h => hnot (Or.inr h)
          omega
        rw [applyWord_pushMap_charVec_of_no_comp A u S hcard_eq]
        simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
          sumFunctional_charVec, hcard_eq, charVec, ite_eq_left hq_img, smul_eq_mul, mul_one, sub_self]
      exact hspan_le hv
    · obtain ⟨w_s, hw_s⟩ := hsync
      obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w_s).mp hw_s
      obtain ⟨u_tq, hu_tq⟩ := hsc t q
      let w_q := w_s ++ u_tq
      have hw_q : ∀ x : Fin n, evalWord A x w_q = q := fun x => by
        rw [evalWord_append, ht x, hu_tq]
      refine ⟨w_q.reverse, charVec S, Submodule.subset_span (Set.mem_singleton _), ?_⟩
      change φ (applyWord (pushMap A) w_q.reverse (charVec S)) ≠ 0
      have hsum_push : sumFunctional n (applyWord (pushMap A) w_q.reverse (charVec S)) = (S.card : ℚ) := by
        simp only [sumFunctional, LinearMap.coe_mk, AddHom.coe_mk]
        simp_rw [applyWord_pushMap_sync_to A w_q q hw_q S]
        rw [Fintype.sum_ite_eq q (fun _ => (S.card : ℚ))]
      simp only [φ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.proj_apply,
        applyWord_pushMap_sync_to A w_q q hw_q S q, ↓reduceIte, hsum_push, smul_eq_mul]
      have h2q : (2 : ℚ) ≤ (S.card : ℚ) := Nat.cast_le.mpr hS2
      nlinarith
  omega

private lemma ac_krylov_multi {n : ℕ} {α : Type*} (hn : 4 ≤ n)
    (A : DFA (Fin n) α) (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A)
    (q : Fin n) (G : Finset (Finset (Fin n))) (hG2 : 2 ≤ G.card)
    (hGprop : ∀ S ∈ G, q ∈ S ∧ 2 ≤ S.card)
    (hGinj : Set.InjOn Finset.card (G : Set (Finset (Fin n))))
    (S₀ : Finset (Fin n)) (hS₀ : S₀ ∈ G)
    (hmin : ∀ T ∈ G, acLen A q S₀ ≤ acLen A q T) :
    acLen A q S₀ ≤ n - Nat.clog 2 G.card := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hex₀ := exists_avoidOrComp (by omega) A hsync q S₀ (hGprop S₀ hS₀).2
  have hLpos : 1 ≤ acLen A q S₀ := acLen_pos A q S₀ (hGprop S₀ hS₀).1 hex₀
  let W0 : Submodule ℚ (Fin n → ℚ) :=
    Submodule.span ℚ ((G.image charVec : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) ⊓ zeroAtSubspace q
  have hkry : acLen A q S₀ ≤ n - Module.finrank ℚ W0 := by
    refine krylov_dim_bound (by omega) (pushMap A) W0 (zeroAtSubspace q) (acLen A q S₀) hLpos
      (by rw [finrank_zeroAtSubspace q]) ?_ ?_
    · intro u hu v hv
      let Ψ : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
        (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ).comp (applyWord (pushMap A) u) -
          (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ)
      have hspan_le : Submodule.span ℚ ((G.image charVec : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) ≤
          LinearMap.ker Ψ := by
        refine Submodule.span_le.mpr ?_
        intro g hg
        change Ψ g = 0
        simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, sub_eq_zero]
        have hg' : g ∈ (G.image charVec : Finset (Fin n → ℚ)) := hg
        rcases Finset.mem_image.mp hg' with ⟨T, hTG, rfl⟩
        have hexT := exists_avoidOrComp (by omega) A hsync q T (hGprop T hTG).2
        have hltT : u.reverse.length < acLen A q T := by
          have := hmin T hTG
          simp only [List.length_reverse]
          omega
        have hnot := (acLen_spec A q T hexT).2 u.reverse hltT
        have hq_img : q ∈ imgSet A u.reverse T := by
          by_contra hq_not
          exact hnot (Or.inl hq_not)
        have hcard_eq : (imgSet A u.reverse T).card = T.card := by
          have hle := card_imgSet_le A u.reverse T
          have hnotlt : ¬ (imgSet A u.reverse T).card < T.card := fun h => hnot (Or.inr h)
          omega
        rw [applyWord_pushMap_charVec_of_no_comp A u T hcard_eq]
        simp [charVec, hq_img, (hGprop T hTG).1]
      have hΨ0 : Ψ v = 0 := hspan_le hv.1
      have hv0 : v q = 0 := hv.2
      change (applyWord (pushMap A) u v) q = 0
      simp only [Ψ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, hv0,
        sub_zero] at hΨ0
      exact hΨ0
    · obtain ⟨w_s, hw_s⟩ := hsync
      obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target A w_s).mp hw_s
      obtain ⟨u_tq, hu_tq⟩ := hsc t q
      let w_q := w_s ++ u_tq
      have hw_q : ∀ x : Fin n, evalWord A x w_q = q := fun x => by
        rw [evalWord_append, ht x, hu_tq]
      obtain ⟨S₁, hS₁, S₂, hS₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.card)
      have hcard_ne : S₁.card ≠ S₂.card := fun heq => hne (hGinj hS₁ hS₂ heq)
      let v : Fin n → ℚ := charVec S₁ - charVec S₂
      have hvW0 : v ∈ W0 := by
        refine ⟨Submodule.sub_mem _ ?_ ?_, ?_⟩
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem charVec hS₁))
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem charVec hS₂))
        · change (charVec S₁ - charVec S₂) q = 0
          simp [charVec, (hGprop S₁ hS₁).1, (hGprop S₂ hS₂).1]
      refine ⟨w_q.reverse, v, hvW0, ?_⟩
      change (applyWord (pushMap A) w_q.reverse v) q ≠ 0
      simp only [v, map_sub, Pi.sub_apply, applyWord_pushMap_sync_to A w_q q hw_q, ↓reduceIte]
      intro hsub
      have heq : (S₁.card : ℚ) = (S₂.card : ℚ) := sub_eq_zero.mp hsub
      exact hcard_ne (Nat.cast_injective heq)
  have hdim := cor2B_dim_zeroAt_ge q G (Finset.card_pos.mp (by omega)) (fun S hS => (hGprop S hS).1)
  change Nat.clog 2 G.card ≤ Module.finrank ℚ W0 at hdim
  omega

/-- **Automaton-Level Strongly Connected Avoiding-Word Bound:**
    Every strongly connected synchronizing `n`-state DFA (`n ≥ 4`) and every state `q` satisfy
    `at(A, q) ≤ avoidingBound n = (n - 2)(n - 1 - ⌊log₂(n - 3)⌋) + 2^{⌊log₂(n - 3)⌋ + 1}`. -/
theorem strongly_connected_avoiding_threshold_le {n : ℕ} {α : Type*}
    (hn : 4 ≤ n) (A : DFA (Fin n) α)
    (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A) (q : Fin n) :
    HasAvoidingThresholdAtMost A q (avoidingBound n) := by
  have hav_sum := avoidingBound_eq_sum n hn
  obtain ⟨a₀, ha₀_nbij⟩ := exists_non_bijective_letter (by omega) A hsync
  have ha₀_ninj : ¬ Function.Injective (fun x : Fin n => A.δ x a₀) := by
    intro hinj
    exact ha₀_nbij ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  set T₁ := imgSet A [a₀] Finset.univ
  have hT₁lt : T₁.card < n := by
    have hle : T₁.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ T₁
    refine lt_of_le_of_ne hle fun heq => ha₀_ninj ?_
    have hinjOn : Set.InjOn (fun x : Fin n => evalWord A x [a₀]) (Finset.univ : Finset (Fin n)) :=
      Finset.injOn_of_card_image_eq (by simpa [T₁, imgSet, Fintype.card_fin] using heq)
    intro x y hxy
    exact hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  by_cases hq₁ : q ∉ T₁
  · refine ⟨[a₀], ?_, hq₁⟩
    simp only [List.length_singleton]
    omega
  · push Not at hq₁
    by_cases hT₁1 : T₁.card = 1
    · obtain ⟨b, hb⟩ := exists_escape_letter (by omega) A hsc q
      have hT₁eq : T₁ = {q} := by
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hT₁1
        have hqy : q = y := Finset.mem_singleton.mp (hy ▸ hq₁)
        rw [hy, hqy]
      refine ⟨[a₀, b], ?_, ?_⟩
      · simp only [List.length_cons, List.length_nil]
        omega
      · unfold IsAvoidWord
        rw [show [a₀, b] = [a₀] ++ [b] from rfl, imgSet_append]
        change q ∉ imgSet A [b] T₁
        rw [hT₁eq]
        intro hm
        obtain ⟨x, hx, hxq⟩ := mem_imgSet.mp hm
        rw [Finset.mem_singleton.mp hx, evalWord_singleton] at hxq
        exact hb hxq
    · have hT₁pos : 1 ≤ T₁.card := Finset.card_pos.mpr ⟨q, hq₁⟩
      have hT₁2 : 2 ≤ T₁.card := by omega
      obtain ⟨chain, w, hwav, hch_b, hch_pw, hwlen⟩ :=
        build_ac_chain (by omega) A hsc hsync q T₁.card T₁ hq₁ hT₁2 rfl
      have hnodup : chain.Nodup :=
        hch_pw.imp (fun {X Y} hlt heq => by rw [heq] at hlt; exact lt_irrefl _ hlt)
      set ℱ : Finset (Finset (Fin n)) := chain.toFinset
      have hℱ_prop : ∀ S ∈ ℱ, q ∈ S ∧ 2 ≤ S.card ∧ S.card < n := by
        intro S hS
        have hb := hch_b S (List.mem_toFinset.mp hS)
        exact ⟨hb.1, hb.2.1, by omega⟩
      have hℱ_inj : Set.InjOn Finset.card (ℱ : Set (Finset (Fin n))) := by
        intro X hX Y hY hcard_eq
        have hXc : X ∈ chain := List.mem_toFinset.mp hX
        have hYc : Y ∈ chain := List.mem_toFinset.mp hY
        by_contra hne
        rcases List.pairwise_iff_getElem.mp hch_pw with hpw_get
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hXc
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hYc
        rcases lt_trichotomy i j with hij | rfl | hji
        · have := hpw_get i j hi hj hij; omega
        · exact hne rfl
        · have := hpw_get j i hj hi hji; omega
      have hℱ_card_le : ℱ.card ≤ n - 2 := by
        have hsub : ℱ.image Finset.card ⊆ Finset.Ico 2 n := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨S, hS, rfl⟩
          have hp := hℱ_prop S hS
          exact Finset.mem_Ico.mpr ⟨hp.2.1, hp.2.2⟩
        calc ℱ.card = (ℱ.image Finset.card).card := (Finset.card_image_of_injOn hℱ_inj).symm
          _ ≤ (Finset.Ico 2 n).card := Finset.card_le_card hsub
          _ = n - 2 := Nat.card_Ico 2 n
      let g : ℕ → ℕ := fun j => if j = 1 then n - 1 else n - Nat.clog 2 j
      have hsum_le : ∑ S ∈ ℱ, acLen A q S ≤ ∑ j ∈ Finset.Ico 1 (n - 1), g j := by
        refine le_trans (sum_le_of_min_bound ℱ (acLen A q) g ?_) ?_
        · intro G hGsub hGne S₀ hS₀ hmin
          by_cases hG1 : G.card = 1
          · simp only [g, ite_eq_left hG1]
            have hp := hℱ_prop S₀ (hGsub hS₀)
            exact ac_krylov_single hn A hsc hsync q S₀ hp.1 hp.2.1
          · have hG2 : 2 ≤ G.card := by
              have := Finset.card_pos.mpr hGne
              omega
            simp only [g, ite_eq_right hG1]
            exact ac_krylov_multi hn A hsc hsync q G hG2
              (fun S hS => ⟨(hℱ_prop S (hGsub hS)).1, (hℱ_prop S (hGsub hS)).2.1⟩)
              (Set.InjOn.mono (Finset.coe_subset.mpr hGsub) hℱ_inj) S₀ hS₀ hmin
        · exact Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
      have hsplit_g : ∑ j ∈ Finset.Ico 1 (n - 1), g j =
          (n - 1) + ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) := by
        have hico : Finset.Ico 1 (n - 1) = insert 1 (Finset.Ico 2 (n - 1)) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnot1 : 1 ∉ Finset.Ico 2 (n - 1) := by simp
        rw [hico, Finset.sum_insert hnot1]
        simp only [g, ↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
        simp only [ite_eq_right (show j ≠ 1 by omega)]
      refine ⟨a₀ :: w, ?_, ?_⟩
      · have hsum_eq : (chain.map (acLen A q)).sum = ∑ S ∈ ℱ, acLen A q S :=
          (List.sum_toFinset (acLen A q) hnodup).symm
        simp only [List.length_cons]
        omega
      · unfold IsAvoidWord
        rw [imgSet_cons]
        exact hwav

end CernyAutomata
