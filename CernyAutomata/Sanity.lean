/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata

import Mathlib.Tactic

/-!
# Hypothesis-Satisfiability Witnesses and Affirmative / Negative Definition Tests for `CernyAutomata`

Provides:
1. Canonical `∃ …, True` hypothesis-satisfiability witnesses for every compared theorem in `Challenge.lean`
   that carries leading binders (including `∀`-headed predicates unfolded by the kernel audit).
2. Both an affirmative and a negative (`¬ …` / `≠`) kernel-checked theorem for every public
   `def` and `structure` exposed in `Challenge.lean`.
-/

@[expose] public section

namespace CernyAutomata

/-! ## Helper Witnesses for Sanity Checks -/

def idDFA2 : DFA (Fin 2) Bool :=
  DFA.mk (fun q _ => q)

private lemma evalWord_idDFA2 (q : Fin 2) (w : List Bool) :
    evalWord idDFA2 q w = q := by
  induction w with
  | nil => rfl
  | cons _ t ih => exact ih

def sampleCorankProfile (n : ℕ) : SinkFreeCorankProfile n where
  δ j := if j = 0 then 1 else 0
  δ_zero := rfl
  δ_frankl j _ := by
    split_ifs with h0
    · subst h0; decide
    · exact Nat.zero_le _
  avoid_or_compress ρ hρ1 _ hgt := by
    rw [ite_eq_right (by omega)] at hgt
    omega

private lemma cerny4_stronglyConnected : IsStronglyConnected (CernyDFA 4 (by omega)) := by
  intro p q
  refine ⟨List.replicate (q.val + 4 - p.val) true, ?_⟩
  apply Fin.ext
  rw [cerny_eval_b_pow]
  have hp := p.isLt
  have hq := q.isLt
  omega

def constTwoDFA (n : ℕ) (hn : 2 ≤ n) : DFA (Fin n) Bool where
  δ _ c :=
    match c with
    | false => ⟨0, by omega⟩
    | true => ⟨1, by omega⟩

private lemma constTwoDFA_sync (n : ℕ) (hn : 2 ≤ n) :
    IsSynchronizing (constTwoDFA n hn) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨[false], ?_⟩
  rw [isSyncWord_iff_exists_unique_target]
  exact ⟨⟨0, by omega⟩, fun _ => rfl⟩

private lemma constTwoDFA_sinkFree (n : ℕ) (hn : 2 ≤ n) :
    IsSinkFree (constTwoDFA n hn) := by
  intro z hz
  by_cases h0 : z.val = 0
  · have h := congrArg Fin.val (hz true)
    dsimp [constTwoDFA] at h
    omega
  · have h := congrArg Fin.val (hz false)
    dsimp [constTwoDFA] at h
    omega

private lemma constTwoDFA_frankl (n : ℕ) (hn : 2 ≤ n) :
    FranklSubsetCompBound (constTwoDFA n hn) := by
  intro S hS2
  refine ⟨[false], ?_, ?_⟩
  · simp only [List.length_singleton]
    set k := Fintype.card (Fin n) - S.card
    have hmul : 2 ≤ (k + 1) * (k + 2) :=
      Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le k))
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k)))
    omega
  · unfold IsCompWord
    have hsub : imgSet (constTwoDFA n hn) [false] S ⊆ ({⟨0, by omega⟩} : Finset (Fin n)) := by
      intro y hy
      obtain ⟨_, _, rfl⟩ := mem_imgSet.mp hy
      exact Finset.mem_singleton_self _
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega

private lemma constTwoDFA_pin (n : ℕ) (hn : 2 ≤ n) :
    PinRank3Bound (constTwoDFA n hn) := by
  intro hn4
  refine ⟨[false], by decide, ?_⟩
  have hsub : imgSet (constTwoDFA n hn) [false] Finset.univ ⊆ ({⟨0, by omega⟩} : Finset (Fin n)) := by
    intro y hy
    obtain ⟨_, _, rfl⟩ := mem_imgSet.mp hy
    exact Finset.mem_singleton_self _
  have hle := Finset.card_le_card hsub
  rw [Finset.card_singleton] at hle
  omega

/-! ## Section 1: Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

section NonVacuityWitnesses

theorem cubicEnvelope_sos_identity_nonvacuous :
    ∃ (_ : ℚ), True :=
  ⟨0, trivial⟩

theorem cubicEnvelope_le_shitovConst_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 ≤ x), True :=
  ⟨0, le_rfl, trivial⟩

theorem cubicEnvelope_eq_shitovConst_iff_nonvacuous :
    ∃ (x : ℚ), ∃ (_ : 0 ≤ x), True :=
  ⟨0, le_rfl, trivial⟩

theorem lemma3_upper_sos_identity_nonvacuous :
    ∃ (_ : ℚ), ∃ (_ : ℚ), True :=
  ⟨0, 0, trivial⟩

theorem lemma3_barrier_all_z_nonvacuous :
    ∃ (y : ℚ), ∃ (_ : ℚ), ∃ (_ : shitovX0 ≤ y), ∃ (_ : y ≤ shitovG), True :=
  ⟨shitovX0, 0, le_rfl, by unfold shitovX0 shitovG; norm_num, trivial⟩

theorem primalS_sum_le_rho_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem primalCubicRatio_closed_form_nonvacuous :
    ∃ (k : ℕ), ∃ (_ : 1 ≤ k), True :=
  ⟨1, le_rfl, trivial⟩

theorem floor_as24ClosedRat_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem as24_small_ge_pinFrankl_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 1 ≤ n), ∃ (_ : n ≤ 158), True :=
  ⟨1, le_rfl, by omega, trivial⟩

theorem as24_lt_pinFrankl_ge_159_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 159 ≤ n), True :=
  ⟨159, le_rfl, trivial⟩

theorem as24_theorem_1_2_sinkfree_ge_159_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : SinkFreeCorankProfile n), ∃ (_ : 159 ≤ n), True :=
  ⟨159, sampleCorankProfile 159, le_rfl, trivial⟩

theorem rystsov_le_as24ClosedPoly_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem exists_pivot_coords_nonvacuous :
    ∃ (n : ℕ), ∃ (V : Submodule ℚ (Fin n → ℚ)), ∃ (P : Finset (Fin n)),
      ∃ (_ : LinearIndependent ℚ (fun i : P => coordEval V i.1)), True :=
  ⟨2, ⊤, ∅, by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact absurd i.2 (Finset.notMem_empty _), trivial⟩

theorem card_zeroOne_in_submodule_le_nonvacuous :
    ∃ (n : ℕ), ∃ (V : Submodule ℚ (Fin n → ℚ)), ∃ (X : Finset (Fin n → ℚ)),
      ∃ (_ : ∀ v ∈ X, v ∈ V), ∃ (_ : ∀ v ∈ X, IsZeroOne v), True :=
  ⟨2, ⊤, {onesVec 2}, fun _ _ => trivial,
    fun v hv => by rw [Finset.mem_singleton.mp hv]; exact onesVec_isZeroOne 2, trivial⟩

theorem card_nonzero_zeroOne_in_submodule_le_nonvacuous :
    ∃ (n : ℕ), ∃ (V : Submodule ℚ (Fin n → ℚ)), ∃ (X : Finset (Fin n → ℚ)),
      ∃ (_ : ∀ v ∈ X, v ∈ V), ∃ (_ : ∀ v ∈ X, IsZeroOne v), ∃ (_ : ∀ v ∈ X, v ≠ 0), True :=
  ⟨2, ⊤, {onesVec 2}, fun _ _ => trivial,
    fun v hv => by rw [Finset.mem_singleton.mp hv]; exact onesVec_isZeroOne 2,
    fun v hv => by rw [Finset.mem_singleton.mp hv]; exact onesVec_ne_zero (by omega), trivial⟩

theorem cor2A_dim_norm0_ge_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 1 ≤ n), ∃ (ℱ : Finset (Finset (Fin n))),
      ∃ (_ : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ), True :=
  ⟨2, by omega, {{0}},
    fun S hS => by
      rw [Finset.mem_singleton.mp hS]
      exact ⟨⟨0, Finset.mem_singleton_self 0⟩, by decide⟩,
    trivial⟩

theorem cor2B_dim_zeroAt_ge_nonvacuous :
    ∃ (n : ℕ), ∃ (q : Fin n), ∃ (ℱ : Finset (Finset (Fin n))),
      ∃ (_ : ℱ.Nonempty), ∃ (_ : ∀ S ∈ ℱ, q ∈ S), True :=
  ⟨2, 0, {{0}}, ⟨{0}, Finset.mem_singleton_self _⟩,
    fun S hS => by rw [Finset.mem_singleton.mp hS]; exact Finset.mem_singleton_self 0, trivial⟩

theorem pow2_distinct_sizes_sum_nonvacuous :
    ∃ (m : ℕ), ∃ (_ : 2 ≤ m), True :=
  ⟨2, le_rfl, trivial⟩

theorem pow2_complement_sum_parity_sharpening_nonvacuous :
    ∃ (m : ℕ), ∃ (_ : 2 ≤ m), ∃ (ℱ : Finset (Finset (Fin (2 ^ m)))),
      ∃ (_ : ℱ.card = 2 ^ m - 2),
      ∃ (_ : ∀ S ∈ ℱ, 2 ≤ S.card ∧ S.card < 2 ^ m),
      ∃ (_ : Set.InjOn Finset.card (ℱ : Set (Finset (Fin (2 ^ m))))), True :=
  ⟨2, le_rfl, {{0, 1}, {0, 1, 2}}, by decide, by decide, by
    intro x hx y hy h
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | rfl | (exfalso; revert h; decide), trivial⟩

theorem eulerianBound_eq_sum_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem avoidingBound_eq_sum_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem eulerianBound_lt_kari_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 5 ≤ n), True :=
  ⟨5, le_rfl, trivial⟩

theorem avoidingBound_lt_szykula_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 5 ≤ n), True :=
  ⟨5, le_rfl, trivial⟩

theorem isPseudoEulerian_of_isEulerian_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : Fintype α),
      ∃ (_ : Nonempty α), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : IsEulerian A), True :=
  ⟨Fin 4, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    eul4Witness1, eul4Witness1_isEulerian, trivial⟩

theorem pseudo_eulerian_reset_threshold_le_nonvacuous :
    ∃ (n : ℕ), ∃ (α : Type), ∃ (_ : Fintype α), ∃ (_ : 3 ≤ n),
      ∃ (A : DFA (Fin n) α), ∃ (_ : IsPseudoEulerian A), ∃ (_ : IsSynchronizing A), True :=
  ⟨4, Bool, inferInstance, by omega, eul4Witness1,
    isPseudoEulerian_of_isEulerian eul4Witness1 eul4Witness1_isEulerian,
    let ⟨w, _, hw⟩ := eul4Witness1_exact_rt.1; ⟨w, hw⟩, trivial⟩

theorem eulerian_reset_threshold_le_nonvacuous :
    ∃ (n : ℕ), ∃ (α : Type), ∃ (_ : Fintype α), ∃ (_ : Nonempty α), ∃ (_ : 3 ≤ n),
      ∃ (A : DFA (Fin n) α), ∃ (_ : IsEulerian A), ∃ (_ : IsSynchronizing A), True :=
  ⟨4, Bool, inferInstance, inferInstance, by omega, eul4Witness1, eul4Witness1_isEulerian,
    let ⟨w, _, hw⟩ := eul4Witness1_exact_rt.1; ⟨w, hw⟩, trivial⟩

theorem strongly_connected_avoiding_threshold_le_nonvacuous :
    ∃ (n : ℕ), ∃ (α : Type), ∃ (_ : 4 ≤ n), ∃ (A : DFA (Fin n) α),
      ∃ (_ : IsStronglyConnected A), ∃ (_ : IsSynchronizing A), ∃ (_ : Fin n), True :=
  ⟨4, Bool, le_rfl, CernyDFA 4 (by omega), cerny4_stronglyConnected,
    ⟨cernySyncWord 4, cernySyncWord_isSyncWord 4 (by omega)⟩, 0, trivial⟩

theorem cerny_upper_bound_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem wielandt_upper_bound_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem rystsov_sink_reset_threshold_le_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (z : Q), ∃ (_ : IsSinkState A z),
      ∃ (_ : IsSynchronizing A), ∃ (_ : 2 ≤ Fintype.card Q), True :=
  ⟨Fin 5, Bool, inferInstance, inferInstance, sink5Witness, 0,
    sink5Witness_sink_and_exact_rt.1,
    let ⟨w, _, hw⟩ := sink5Witness_sink_and_exact_rt.2.1; ⟨w, hw⟩, by decide, trivial⟩

theorem rystsovSinkDFA_exact_rt_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem cmaxCerny_two_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 2 ≤ n), True :=
  ⟨2, le_rfl, trivial⟩

theorem cmaxCerny_sub_cmaxWielandt_nonvacuous :
    ∃ (n : ℕ), ∃ (k : ℕ), ∃ (_ : 2 ≤ k), ∃ (_ : k ≤ n), True :=
  ⟨2, 2, le_rfl, le_rfl, trivial⟩

theorem cerny_ext_exact_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 2 ≤ n), ∃ (s : ℕ), ∃ (_ : 1 ≤ s), ∃ (_ : s < n), True :=
  ⟨2, le_rfl, 1, le_rfl, by omega, trivial⟩

theorem wielandt_ext_exact_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), ∃ (s : ℕ), ∃ (_ : 1 ≤ s), ∃ (_ : s < n), True :=
  ⟨3, le_rfl, 1, le_rfl, by omega, trivial⟩

theorem wielandt_avoiding_exact_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), ∃ (_ : Fin n), True :=
  ⟨3, le_rfl, 0, trivial⟩

theorem frobeniusNotInSemigroup_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), ∃ (_ : ℕ), ∃ (_ : ℕ), True :=
  ⟨3, le_rfl, 0, 0, trivial⟩

theorem wielandt_exact_rt_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 3 ≤ n), True :=
  ⟨3, le_rfl, trivial⟩

theorem cerny_cmax_exact_nonvacuous :
    ∃ (n : ℕ), ∃ (k : ℕ), ∃ (_ : 2 ≤ n), ∃ (_ : 2 ≤ k), ∃ (_ : k ≤ n), True :=
  ⟨2, 2, le_rfl, le_rfl, le_rfl, trivial⟩

theorem wielandt_cmax_exact_nonvacuous :
    ∃ (n : ℕ), ∃ (k : ℕ), ∃ (_ : 3 ≤ n), ∃ (_ : 2 ≤ k), ∃ (_ : k ≤ n), True :=
  ⟨3, 2, le_rfl, le_rfl, by omega, trivial⟩

theorem cerny_rank_wall_barrier_nonvacuous :
    ∃ (n : ℕ), ∃ (_ : 4 ≤ n), True :=
  ⟨4, le_rfl, trivial⟩

theorem eul4Witness1_isEulerian_nonvacuous :
    ∃ (_ : Fin 4), True :=
  ⟨0, trivial⟩

theorem eul6Witness_isEulerian_nonvacuous :
    ∃ (_ : Fin 6), True :=
  ⟨0, trivial⟩

theorem martyugin7Witness_isEulerian_nonvacuous :
    ∃ (_ : Fin 7), True :=
  ⟨0, trivial⟩

theorem binary_sink5_reset_threshold_le_9_nonvacuous :
    ∃ (A : DFA (Fin 5) Bool), ∃ (z : Fin 5),
      ∃ (_ : IsSinkState A z), ∃ (_ : IsSynchronizing A), True :=
  ⟨sink5Witness, 0, sink5Witness_sink_and_exact_rt.1,
    let ⟨w, _, hw⟩ := sink5Witness_sink_and_exact_rt.2.1; ⟨w, hw⟩, trivial⟩

theorem szykula_lemma2_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (S : Finset Q), ∃ (T : Finset Q),
      ∃ (_ : T.Nonempty), ∃ (_ : T ⊂ S),
      ∃ (_ : ∃ w : List α, ¬ (T ⊆ imgSet A w S)), True :=
  ⟨Fin 2, Bool, inferInstance, inferInstance, CernyDFA 2 (by omega),
    Finset.univ, {0}, ⟨0, by simp⟩, lt_of_le_of_ne (Finset.subset_univ _) (by decide),
    ⟨[false], by decide⟩, trivial⟩

theorem pin_frankl_dfa_bound_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 1 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A),
      ∃ (_ : FranklSubsetCompBound A), ∃ (_ : PinRank3Bound A), True :=
  ⟨Fin 4, Bool, inferInstance, inferInstance, constTwoDFA 4 (by omega),
    by simp, constTwoDFA_sync 4 (by omega), constTwoDFA_frankl 4 (by omega),
    constTwoDFA_pin 4 (by omega), trivial⟩

theorem as24_sinkfree_dfa_bound_ge_159_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 159 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A),
      ∃ (_ : IsSinkFree A), ∃ (_ : FranklSubsetCompBound A), True :=
  ⟨Fin 159, Bool, inferInstance, inferInstance, constTwoDFA 159 (by omega),
    by simp, constTwoDFA_sync 159 (by omega), constTwoDFA_sinkFree 159 (by omega),
    constTwoDFA_frankl 159 (by omega), trivial⟩

theorem as24_dfa_bound_all_n_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 1 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A),
      ∃ (_ : FranklSubsetCompBound A), True :=
  ⟨Fin 159, Bool, inferInstance, inferInstance, constTwoDFA 159 (by omega),
    by simp, constTwoDFA_sync 159 (by omega), constTwoDFA_frankl 159 (by omega), trivial⟩

theorem frankl_subset_comp_bound_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : IsSynchronizing A),
      ∃ (S : Finset Q), ∃ (_ : 2 ≤ S.card), True :=
  ⟨Fin 2, Bool, inferInstance, inferInstance, constTwoDFA 2 (by omega),
    constTwoDFA_sync 2 (by omega), Finset.univ, by decide, trivial⟩

theorem as24_sinkfree_dfa_bound_ge_159_unconditional_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 159 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A),
      ∃ (_ : IsSinkFree A), True :=
  ⟨Fin 159, Bool, inferInstance, inferInstance, constTwoDFA 159 (by omega),
    by simp, constTwoDFA_sync 159 (by omega), constTwoDFA_sinkFree 159 (by omega), trivial⟩

theorem as24_dfa_bound_all_n_unconditional_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 1 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A), True :=
  ⟨Fin 159, Bool, inferInstance, inferInstance, constTwoDFA 159 (by omega),
    by simp, constTwoDFA_sync 159 (by omega), trivial⟩

theorem pin_rank3_bound_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : IsSynchronizing A), ∃ (_ : 4 ≤ Fintype.card Q), True :=
  ⟨Fin 4, Bool, inferInstance, inferInstance, constTwoDFA 4 (by omega),
    constTwoDFA_sync 4 (by omega), by simp, trivial⟩

theorem pin_frankl_dfa_bound_unconditional_nonvacuous :
    ∃ (Q : Type), ∃ (α : Type), ∃ (_ : Fintype Q), ∃ (_ : DecidableEq Q),
      ∃ (A : DFA Q α), ∃ (_ : 1 ≤ Fintype.card Q), ∃ (_ : IsSynchronizing A), True :=
  ⟨Fin 4, Bool, inferInstance, inferInstance, constTwoDFA 4 (by omega),
    by simp, constTwoDFA_sync 4 (by omega), trivial⟩

end NonVacuityWitnesses

/-! ## Section 2: Affirmative & Negative Definition Tests (All 80 Public Definitions/Structures) -/

section DefinitionTests

-- 1. DFA
theorem sanity_DFA_pos :
    (DFA.mk (Q := Fin 2) (α := Bool) (fun q _ => q)).δ 0 false = 0 := by decide

theorem sanity_DFA_neg :
    (DFA.mk (Q := Fin 2) (α := Bool) (fun q _ => q)).δ 0 false ≠ 1 := by decide

-- 2. evalWord
theorem sanity_evalWord_pos :
    evalWord (CernyDFA 2 (by omega)) 0 [false] = 1 := by decide

theorem sanity_evalWord_neg :
    evalWord (CernyDFA 2 (by omega)) 0 [false] ≠ 0 := by decide

-- 3. imgSet
theorem sanity_imgSet_pos :
    imgSet (CernyDFA 2 (by omega)) [false] Finset.univ = {1} := by decide

theorem sanity_imgSet_neg :
    imgSet (CernyDFA 2 (by omega)) [true] Finset.univ ≠ {1} := by decide

-- 4. preimgSet
theorem sanity_preimgSet_pos :
    preimgSet (CernyDFA 2 (by omega)) [false] {1} = Finset.univ := by decide

theorem sanity_preimgSet_neg :
    preimgSet (CernyDFA 2 (by omega)) [false] {0} ≠ Finset.univ := by decide

-- 5. IsSyncWord
theorem sanity_IsSyncWord_pos :
    IsSyncWord (CernyDFA 2 (by omega)) [false] := by
  unfold IsSyncWord; decide

theorem sanity_IsSyncWord_neg :
    ¬ IsSyncWord (CernyDFA 2 (by omega)) [] := by
  unfold IsSyncWord; decide

-- 6. IsSynchronizing
theorem sanity_IsSynchronizing_pos :
    IsSynchronizing (CernyDFA 2 (by omega)) :=
  ⟨[false], sanity_IsSyncWord_pos⟩

theorem sanity_IsSynchronizing_neg :
    ¬ IsSynchronizing idDFA2 := by
  rintro ⟨w, hw⟩
  obtain ⟨t, ht⟩ := (isSyncWord_iff_exists_unique_target idDFA2 w).mp hw
  have h0 := ht 0
  have h1 := ht 1
  rw [evalWord_idDFA2] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

-- 7. HasResetThresholdAtMost
theorem sanity_HasResetThresholdAtMost_pos :
    HasResetThresholdAtMost (CernyDFA 2 (by omega)) 1 :=
  cerny_upper_bound 2 (by omega)

theorem sanity_HasResetThresholdAtMost_neg :
    ¬ HasResetThresholdAtMost (CernyDFA 2 (by omega)) 0 := by
  rintro ⟨w, hwlen, hwsync⟩
  cases w with
  | nil => exact sanity_IsSyncWord_neg hwsync
  | cons _ _ => simp at hwlen

-- 8. HasExactResetThreshold
theorem sanity_HasExactResetThreshold_pos :
    HasExactResetThreshold eul4Witness1 5 :=
  eul4Witness1_exact_rt

theorem sanity_HasExactResetThreshold_neg :
    ¬ HasExactResetThreshold eul4Witness1 4 := by
  intro h
  obtain ⟨w, hlen, hsync⟩ := h.1
  have hge := eul4Witness1_exact_rt.2 w hsync
  omega

-- 9. IsAvoidWord
theorem sanity_IsAvoidWord_pos :
    IsAvoidWord (CernyDFA 2 (by omega)) 0 [false] := by
  unfold IsAvoidWord; decide

theorem sanity_IsAvoidWord_neg :
    ¬ IsAvoidWord (CernyDFA 2 (by omega)) 1 [false] := by
  unfold IsAvoidWord; decide

-- 10. HasExactAvoidingThreshold
theorem sanity_HasExactAvoidingThreshold_pos :
    HasExactAvoidingThreshold tern3AvoidWitness 0 4 :=
  tern3AvoidWitness_exact_at_and_rt.1

theorem sanity_HasExactAvoidingThreshold_neg :
    ¬ HasExactAvoidingThreshold tern3AvoidWitness 0 3 := by
  intro h
  obtain ⟨w, hlen, hav⟩ := h.1
  have hge := tern3AvoidWitness_exact_at_and_rt.1.2 w hav
  omega

-- 11. IsCompWord
theorem sanity_IsCompWord_pos :
    IsCompWord (CernyDFA 2 (by omega)) Finset.univ [false] := by
  unfold IsCompWord; decide

theorem sanity_IsCompWord_neg :
    ¬ IsCompWord (CernyDFA 2 (by omega)) Finset.univ [true] := by
  unfold IsCompWord; decide

-- 12. IsExtWord
theorem sanity_IsExtWord_pos :
    IsExtWord (CernyDFA 2 (by omega)) {1} [false] := by
  unfold IsExtWord; decide

theorem sanity_IsExtWord_neg :
    ¬ IsExtWord (CernyDFA 2 (by omega)) {0} [false] := by
  unfold IsExtWord; decide

-- 13. IsSinkState
theorem sanity_IsSinkState_pos :
    IsSinkState sink5Witness 0 :=
  sink5Witness_sink_and_exact_rt.1

theorem sanity_IsSinkState_neg :
    ¬ IsSinkState (CernyDFA 2 (by omega)) 0 :=
  fun h => absurd (h false) (by decide)

-- 14. IsEulerian
theorem sanity_IsEulerian_pos :
    IsEulerian eul4Witness1 :=
  eul4Witness1_isEulerian

theorem sanity_IsEulerian_neg :
    ¬ IsEulerian (CernyDFA 2 (by omega)) := by
  unfold IsEulerian; decide

-- 15. CernyDFA
theorem sanity_CernyDFA_pos :
    (CernyDFA 2 (by omega)).δ 0 false = 1 := by decide

theorem sanity_CernyDFA_neg :
    (CernyDFA 2 (by omega)).δ 0 false ≠ 0 := by decide

-- 16. WielandtDFA
theorem sanity_WielandtDFA_pos :
    (WielandtDFA 3 (by omega)).δ 2 false = 1 := by decide

theorem sanity_WielandtDFA_neg :
    (WielandtDFA 3 (by omega)).δ 2 false ≠ 0 := by decide

-- 17. RystsovSinkDFA
theorem sanity_RystsovSinkDFA_pos :
    (RystsovSinkDFA 2 (by omega)).δ 1 0 = 0 := by decide

theorem sanity_RystsovSinkDFA_neg :
    (RystsovSinkDFA 2 (by omega)).δ 1 0 ≠ 1 := by decide

-- 18. shitovConst
theorem sanity_shitovConst_pos :
    shitovConst = 8257 / 49923 := rfl

theorem sanity_shitovConst_neg :
    shitovConst ≠ 1 / 6 := by
  unfold shitovConst; norm_num

-- 19. shitovG
theorem sanity_shitovG_pos :
    shitovG = 125 / 258 := rfl

theorem sanity_shitovG_neg :
    shitovG ≠ 1 / 2 := by
  unfold shitovG; norm_num

-- 20. shitovX0
theorem sanity_shitovX0_pos :
    shitovX0 = 25 / 129 := rfl

theorem sanity_shitovX0_neg :
    shitovX0 ≠ 0 := by
  unfold shitovX0; norm_num

-- 21. shitovH
theorem sanity_shitovH_pos :
    shitovH = 125 / 16641 := shitovH_eq

theorem sanity_shitovH_neg :
    shitovH ≠ 0 := by
  rw [shitovH_eq]; norm_num

-- 22. cubicEnvelope
theorem sanity_cubicEnvelope_pos :
    cubicEnvelope shitovX0 shitovG = shitovConst :=
  (cubicEnvelope_eq_shitovConst_iff (by unfold shitovX0; norm_num)).mpr rfl

theorem sanity_cubicEnvelope_neg :
    cubicEnvelope 0 shitovG ≠ shitovConst :=
  fun h => absurd ((cubicEnvelope_eq_shitovConst_iff le_rfl).mp h) (by unfold shitovX0; norm_num)

-- 23. primalLam
theorem sanity_primalLam_pos :
    primalLam 0 = 0 := by
  unfold primalLam shitovX0; norm_num

theorem sanity_primalLam_neg :
    primalLam shitovX0 ≠ 0 := by
  unfold primalLam shitovX0; norm_num

-- 24. lemma3Upper
theorem sanity_lemma3Upper_pos :
    lemma3Upper shitovX0 shitovX0 = 25 * shitovX0 ^ 2 / 8 := by
  unfold lemma3Upper shitovX0; norm_num

theorem sanity_lemma3Upper_neg :
    lemma3Upper shitovX0 shitovX0 ≠ 0 := by
  unfold lemma3Upper shitovX0; norm_num

-- 25. lemma3Bound
theorem sanity_lemma3Bound_pos :
    lemma3Bound shitovX0 0 = 2 * shitovX0 ^ 2 := by
  unfold lemma3Bound primalLam shitovX0; norm_num

theorem sanity_lemma3Bound_neg :
    lemma3Bound shitovX0 0 ≠ 0 := by
  unfold lemma3Bound primalLam shitovX0; norm_num

-- 26. primalS
theorem sanity_primalS_pos :
    primalS 1 50 = 51 / 4 := by
  unfold primalS; norm_num

theorem sanity_primalS_neg :
    primalS 1 50 ≠ 0 := by
  unfold primalS; norm_num

-- 27. primalPrefixTS
theorem sanity_primalPrefixTS_pos :
    primalPrefixTS 1 50 = (50 : ℚ) ^ 2 / 4 + (50 : ℚ) / 4 := by
  rw [primalPrefixTS_lt_gamma 1 le_rfl 50 le_rfl (by omega)]
  norm_num

theorem sanity_primalPrefixTS_neg :
    primalPrefixTS 1 50 ≠ 0 := by
  rw [sanity_primalPrefixTS_pos]; norm_num

-- 28. primalPhi
theorem sanity_primalPhi_pos :
    0 < primalPhi 1 := by
  have h := primalPhi_closed_form 1 le_rfl
  norm_num at h
  rw [h]
  norm_num

theorem sanity_primalPhi_neg :
    primalPhi 1 ≠ 0 :=
  ne_of_gt sanity_primalPhi_pos

-- 29. primalCubicRatio
theorem sanity_primalCubicRatio_pos :
    primalCubicRatio 20 = 45449829331 / 274776192000 :=
  primalCubicRatio_k20.1

theorem sanity_primalCubicRatio_neg :
    primalCubicRatio 20 ≠ shitovConst :=
  ne_of_gt primalCubicRatio_k20.2.2

-- 30. pinFrankl
theorem sanity_pinFrankl_pos :
    pinFrankl 4 = 9 := by decide

theorem sanity_pinFrankl_neg :
    pinFrankl 4 ≠ 10 := by decide

-- 31. as24ClosedRat
theorem sanity_as24ClosedRat_pos :
    as24ClosedRat 0 = 0 := by
  unfold as24ClosedRat; norm_num

theorem sanity_as24ClosedRat_neg :
    as24ClosedRat 1 ≠ 0 := by
  unfold as24ClosedRat shitovConst; norm_num

-- 32. as24ClosedPoly
theorem sanity_as24ClosedPoly_pos :
    as24ClosedPoly 159 = 669889 :=
  as24_crossover_158_159.2.2.1

theorem sanity_as24ClosedPoly_neg :
    as24ClosedPoly 159 ≠ pinFrankl 159 :=
  ne_of_lt (as24_lt_pinFrankl_ge_159 159 le_rfl)

-- 33. threeRegimeClosedPoly
theorem sanity_threeRegimeClosedPoly_pos :
    threeRegimeClosedPoly 1101 < pinFrankl 1101 :=
  three_regime_crossover_1101.2 1101 le_rfl

theorem sanity_threeRegimeClosedPoly_neg :
    threeRegimeClosedPoly 1101 ≠ pinFrankl 1101 :=
  ne_of_lt (three_regime_crossover_1101.2 1101 le_rfl)

-- 34. szykulaPoly
theorem sanity_szykulaPoly_pos :
    szykulaPoly 724 < pinFrankl 724 :=
  szykula_crossover_724.2 724 le_rfl

theorem sanity_szykulaPoly_neg :
    szykulaPoly 724 ≠ pinFrankl 724 :=
  ne_of_lt (szykula_crossover_724.2 724 le_rfl)

-- 35. oneSixthPoly
theorem sanity_oneSixthPoly_pos :
    oneSixthPoly 1000 = 165561374 :=
  as24_refute_one_sixth_at_1000.2.2.1

theorem sanity_oneSixthPoly_neg :
    oneSixthPoly 1000 ≠ 0 := by
  rw [as24_refute_one_sixth_at_1000.2.2.1]; decide

-- 36. harmonicSum
theorem sanity_harmonicSum_pos :
    harmonicSum 1 2 = 1 / 2 := by
  unfold harmonicSum
  rw [show Finset.Ico 1 2 = {1} by decide, Finset.sum_singleton]
  norm_num

theorem sanity_harmonicSum_neg :
    harmonicSum 1 2 ≠ 0 := by
  rw [sanity_harmonicSum_pos]; norm_num

-- 37. dualUpperBound
theorem sanity_dualUpperBound_pos :
    ⌊dualUpperBound 1000 200 200 484⌋ = 165566213 :=
  as24_refute_one_sixth_at_1000.2.1

theorem sanity_dualUpperBound_neg :
    dualUpperBound 1000 200 200 484 ≠ 0 := by
  intro h
  have hfl := as24_refute_one_sixth_at_1000.2.1
  rw [h] at hfl
  norm_num at hfl

-- 38. SinkFreeCorankProfile
theorem sanity_SinkFreeCorankProfile_pos :
    SinkFreeCorankProfile.δ (sampleCorankProfile 159) 0 = 1 := by decide

theorem sanity_SinkFreeCorankProfile_neg :
    SinkFreeCorankProfile.δ (sampleCorankProfile 159) 0 ≠ 0 := by decide

-- 39. SinkFreeCorankProfile.totalReset
theorem sanity_totalReset_pos :
    SinkFreeCorankProfile.totalReset (sampleCorankProfile 159) ≤ as24ClosedPoly 159 :=
  as24_theorem_1_2_sinkfree_ge_159 (sampleCorankProfile 159) le_rfl

theorem sanity_totalReset_neg :
    SinkFreeCorankProfile.totalReset (sampleCorankProfile 159) ≠ 0 := by
  unfold SinkFreeCorankProfile.totalReset sampleCorankProfile
  dsimp only
  have h0 : (0 : ℕ) ∈ Finset.range (159 - 1) := by decide
  have hle : (if (0 : ℕ) = 0 then 1 else 0) ≤
      ∑ j ∈ Finset.range (159 - 1), (if j = 0 then 1 else 0) :=
    Finset.single_le_sum (f := fun j => if j = 0 then 1 else 0) (fun _ _ => Nat.zero_le _) h0
  simp only [↓reduceIte] at hle
  omega

-- 40. charVec
theorem sanity_charVec_pos :
    charVec ({0} : Finset (Fin 2)) 0 = 1 := by
  rw [charVec, ite_eq_left (Finset.mem_singleton_self 0)]

theorem sanity_charVec_neg :
    charVec ({0} : Finset (Fin 2)) 1 ≠ 1 := by
  have h : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  rw [charVec, ite_eq_right h]
  norm_num

-- 41. onesVec
theorem sanity_onesVec_pos :
    onesVec 2 0 = 1 := rfl

theorem sanity_onesVec_neg :
    onesVec 2 ≠ 0 :=
  onesVec_ne_zero (by omega)

-- 42. IsZeroOne
theorem sanity_IsZeroOne_pos :
    IsZeroOne (onesVec 2) :=
  onesVec_isZeroOne 2

theorem sanity_IsZeroOne_neg :
    ¬ IsZeroOne (fun _ : Fin 2 => (2 : ℚ)) := by
  intro h
  rcases h 0 with h0 | h1
  · norm_num at h0
  · norm_num at h1

-- 43. sumFunctional
theorem sanity_sumFunctional_pos :
    sumFunctional 2 (onesVec 2) = 2 := by
  simp only [sumFunctional, onesVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem sanity_sumFunctional_neg :
    sumFunctional 2 (onesVec 2) ≠ 0 := by
  rw [sanity_sumFunctional_pos]; norm_num

-- 44. zeroSumSubspace
theorem sanity_zeroSumSubspace_pos :
    (0 : Fin 2 → ℚ) ∈ zeroSumSubspace 2 :=
  (zeroSumSubspace 2).zero_mem

theorem sanity_zeroSumSubspace_neg :
    ¬ (onesVec 2 ∈ zeroSumSubspace 2) := by
  intro h
  change sumFunctional 2 (onesVec 2) = 0 at h
  exact sanity_sumFunctional_neg h

-- 45. zeroAtSubspace
theorem sanity_zeroAtSubspace_pos :
    charVec ({1} : Finset (Fin 2)) ∈ zeroAtSubspace (0 : Fin 2) := by
  change charVec ({1} : Finset (Fin 2)) 0 = 0
  have h : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)) := by decide
  rw [charVec, ite_eq_right h]

theorem sanity_zeroAtSubspace_neg :
    ¬ (onesVec 2 ∈ zeroAtSubspace (0 : Fin 2)) := by
  intro h
  change onesVec 2 0 = 0 at h
  norm_num [onesVec] at h

-- 46. coordEval
theorem sanity_coordEval_pos :
    coordEval (⊤ : Submodule ℚ (Fin 2 → ℚ)) 0 ⟨onesVec 2, trivial⟩ = 1 := rfl

theorem sanity_coordEval_neg :
    coordEval (⊤ : Submodule ℚ (Fin 2 → ℚ)) 0 ⟨onesVec 2, trivial⟩ ≠ 0 := by
  change (1 : ℚ) ≠ 0; norm_num

-- 47. restrictCoords
theorem sanity_restrictCoords_pos :
    restrictCoords (⊤ : Submodule ℚ (Fin 2 → ℚ)) {0} ⟨onesVec 2, trivial⟩
      ⟨0, Finset.mem_singleton_self 0⟩ = 1 := rfl

theorem sanity_restrictCoords_neg :
    restrictCoords (⊤ : Submodule ℚ (Fin 2 → ℚ)) {0} ⟨onesVec 2, trivial⟩
      ⟨0, Finset.mem_singleton_self 0⟩ ≠ 0 := by
  change (1 : ℚ) ≠ 0; norm_num

-- 48. c5CollisionS1
theorem sanity_c5CollisionS1_pos :
    c5CollisionS1.card = 4 := by decide

theorem sanity_c5CollisionS1_neg :
    c5CollisionS1 ≠ c5CollisionS2 := by decide

-- 49. c5CollisionS2
theorem sanity_c5CollisionS2_pos :
    c5CollisionS2.card = 3 := by decide

theorem sanity_c5CollisionS2_neg :
    c5CollisionS2 ≠ c5CollisionS1 := by decide

-- 50. eulerianBound
theorem sanity_eulerianBound_pos :
    eulerianBound 4 = 7 :=
  eulerianBoundPow2_values.1

theorem sanity_eulerianBound_neg :
    eulerianBound 4 ≠ 6 := by
  rw [eulerianBoundPow2_values.1]; decide

-- 51. isPow2Ge4
theorem sanity_isPow2Ge4_pos :
    isPow2Ge4 4 :=
  (isPow2Ge4_iff 4).mpr ⟨2, le_rfl, rfl⟩

theorem sanity_isPow2Ge4_neg :
    ¬ isPow2Ge4 5 := by
  unfold isPow2Ge4; decide

-- 52. eulerianBoundPow2
theorem sanity_eulerianBoundPow2_pos :
    eulerianBoundPow2 4 = 6 :=
  eulerianBoundPow2_values.2.1

theorem sanity_eulerianBoundPow2_neg :
    eulerianBoundPow2 4 ≠ 7 := by
  rw [eulerianBoundPow2_values.2.1]; decide

-- 53. avoidingBound
theorem sanity_avoidingBound_pos :
    avoidingBound 5 = 13 := by
  unfold avoidingBound; decide

theorem sanity_avoidingBound_neg :
    avoidingBound 5 ≠ 14 := by
  unfold avoidingBound; decide

-- 54. IsPseudoEulerian
theorem sanity_IsPseudoEulerian_pos :
    IsPseudoEulerian eul4Witness1 :=
  isPseudoEulerian_of_isEulerian eul4Witness1 eul4Witness1_isEulerian

theorem sanity_IsPseudoEulerian_neg :
    ¬ IsPseudoEulerian (DFA.mk (Q := Fin 2) (α := Bool) (fun _ _ => 0)) := by
  rintro ⟨w, _, _, hbal⟩
  have h1 := hbal 1
  dsimp only at h1
  have hempty : Finset.univ.filter (fun _ : Fin 2 => (0 : Fin 2) = 1) = ∅ := by decide
  simp only [hempty, Finset.card_empty, Nat.cast_zero, zero_mul, Finset.sum_const_zero] at h1
  norm_num at h1

-- 55. IsStronglyConnected
theorem sanity_IsStronglyConnected_pos :
    IsStronglyConnected (CernyDFA 4 (by omega)) :=
  cerny4_stronglyConnected

theorem sanity_IsStronglyConnected_neg :
    ¬ IsStronglyConnected sink5Witness := by
  intro h
  obtain ⟨w, hw⟩ := h 0 1
  rw [evalWord_sink sink5Witness_sink_and_exact_rt.1] at hw
  exact absurd hw (by decide)

-- 56. HasAvoidingThresholdAtMost
theorem sanity_HasAvoidingThresholdAtMost_pos :
    HasAvoidingThresholdAtMost tern3AvoidWitness 0 4 :=
  let ⟨w, hl, ha⟩ := tern3AvoidWitness_exact_at_and_rt.1.1
  ⟨w, hl.le, ha⟩

theorem sanity_HasAvoidingThresholdAtMost_neg :
    ¬ HasAvoidingThresholdAtMost tern3AvoidWitness 0 3 := by
  rintro ⟨w, hl, ha⟩
  have hge := tern3AvoidWitness_exact_at_and_rt.1.2 w ha
  omega

-- 57. cmaxCerny
theorem sanity_cmaxCerny_pos :
    cmaxCerny 4 2 = 6 := by decide

theorem sanity_cmaxCerny_neg :
    cmaxCerny 4 2 ≠ 5 := by decide

-- 58. cmaxWielandt
theorem sanity_cmaxWielandt_pos :
    cmaxWielandt 4 2 = 5 := by decide

theorem sanity_cmaxWielandt_neg :
    cmaxWielandt 4 2 ≠ 6 := by decide

-- 59. prefixSubset
theorem sanity_prefixSubset_pos :
    (prefixSubset 4 2).card = 2 :=
  card_prefixSubset 4 2 (by omega)

theorem sanity_prefixSubset_neg :
    prefixSubset 4 2 ≠ Finset.univ := by decide

-- 60. eul4Witness1
theorem sanity_eul4Witness1_pos :
    eul4Witness1.δ 0 true = 1 := by decide

theorem sanity_eul4Witness1_neg :
    eul4Witness1.δ 0 true ≠ 0 := by decide

-- 61. eul4Witness2
theorem sanity_eul4Witness2_pos :
    eul4Witness2.δ 1 false = 2 := by decide

theorem sanity_eul4Witness2_neg :
    eul4Witness2.δ 1 false ≠ 0 := by decide

-- 62. tern3AvoidWitness
theorem sanity_tern3AvoidWitness_pos :
    tern3AvoidWitness.δ 0 0 = 1 := by decide

theorem sanity_tern3AvoidWitness_neg :
    tern3AvoidWitness.δ 0 0 ≠ 0 := by decide

-- 63. eul6Witness
theorem sanity_eul6Witness_pos :
    eul6Witness.δ 2 false = 3 := by decide

theorem sanity_eul6Witness_neg :
    eul6Witness.δ 2 false ≠ 0 := by decide

-- 64. martyugin7Witness
theorem sanity_martyugin7Witness_pos :
    martyugin7Witness.δ 1 false = 2 := by decide

theorem sanity_martyugin7Witness_neg :
    martyugin7Witness.δ 1 false ≠ 0 := by decide

-- 65. sink5Witness
theorem sanity_sink5Witness_pos :
    sink5Witness.δ 0 false = 0 := by decide

theorem sanity_sink5Witness_neg :
    sink5Witness.δ 2 false ≠ 2 := by decide

-- 66. sink6Witness
theorem sanity_sink6Witness_pos :
    sink6Witness.δ 0 false = 0 := by decide

theorem sanity_sink6Witness_neg :
    sink6Witness.δ 2 false ≠ 2 := by decide

-- 67. HasExactRankThreshold
theorem sanity_HasExactRankThreshold_pos :
    HasExactRankThreshold kari6DFA 2 17 :=
  kari6_corank4_threshold_eq_17

theorem sanity_HasExactRankThreshold_neg :
    ¬ HasExactRankThreshold kari6DFA 2 16 := by
  intro h
  obtain ⟨w, hlen, hcard⟩ := h.1
  have hge := kari6_corank4_threshold_eq_17.2 w hcard
  omega

-- 68. kari6DFA
theorem sanity_kari6DFA_pos :
    kari6DFA.δ 2 true = 5 := by decide

theorem sanity_kari6DFA_neg :
    kari6DFA.δ 2 true ≠ 2 := by decide

-- 69. IsSinkFree
theorem sanity_IsSinkFree_pos :
    IsSinkFree (constTwoDFA 2 (by omega)) :=
  constTwoDFA_sinkFree 2 (by omega)

theorem sanity_IsSinkFree_neg :
    ¬ IsSinkFree idDFA2 := by
  intro h
  exact h 0 (fun _ => rfl)

-- 70. FranklSubsetCompBound
theorem sanity_FranklSubsetCompBound_pos :
    FranklSubsetCompBound (constTwoDFA 2 (by omega)) :=
  constTwoDFA_frankl 2 (by omega)

theorem sanity_FranklSubsetCompBound_neg :
    ¬ FranklSubsetCompBound idDFA2 := by
  intro h
  obtain ⟨w, _, hwcomp⟩ := h Finset.univ (by decide)
  unfold IsCompWord at hwcomp
  have himg : imgSet idDFA2 w Finset.univ = Finset.univ := by
    ext y
    simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]
    exact ⟨y, evalWord_idDFA2 y w⟩
  rw [himg] at hwcomp
  omega

-- 71. PinRank3Bound
theorem sanity_PinRank3Bound_pos :
    PinRank3Bound (constTwoDFA 4 (by omega)) :=
  constTwoDFA_pin 4 (by omega)

theorem sanity_PinRank3Bound_neg :
    ¬ PinRank3Bound (DFA.mk (Q := Fin 4) (α := Bool) (fun q _ => q)) := by
  intro h
  obtain ⟨w, _, hwcard⟩ := h (by simp)
  have hfix : ∀ (u : List Bool) (q : Fin 4),
      evalWord (DFA.mk (Q := Fin 4) (α := Bool) (fun q _ => q)) q u = q := by
    intro u q
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  have himg : imgSet (DFA.mk (Q := Fin 4) (α := Bool) (fun q _ => q)) w Finset.univ = Finset.univ := by
    ext y
    simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]
    exact ⟨y, hfix w y⟩
  rw [himg] at hwcard
  simp only [Finset.card_univ, Fintype.card_fin] at hwcard
  omega

-- 72. HasExactCompThreshold
theorem sanity_HasExactCompThreshold_pos :
    HasExactCompThreshold b3DFA 2 3 :=
  b3_full_profile.2.2.1.1

theorem sanity_HasExactCompThreshold_neg :
    ¬ HasExactCompThreshold b3DFA 2 2 := by
  intro h
  obtain ⟨S, hScard, hlo⟩ := b3_full_profile.2.2.1.1.2
  obtain ⟨w, hwlen, hwcomp⟩ := h.1 S hScard
  have hge := hlo w hwcomp
  omega

-- 73. HasExactExtThreshold
theorem sanity_HasExactExtThreshold_pos :
    HasExactExtThreshold b3DFA 1 2 :=
  b3_full_profile.2.2.2.1.1

theorem sanity_HasExactExtThreshold_neg :
    ¬ HasExactExtThreshold b3DFA 1 1 := by
  intro h
  obtain ⟨S, hScard, hlo⟩ := b3_full_profile.2.2.2.1.1.2
  obtain ⟨w, hwlen, hwext⟩ := h.1 S hScard
  have hge := hlo w hwext
  omega

-- 74. b3DFA
theorem sanity_b3DFA_pos :
    b3DFA.δ 0 false = 1 := by decide

theorem sanity_b3DFA_neg :
    b3DFA.δ 0 false ≠ 0 := by decide

-- 75. t31DFA
theorem sanity_t31DFA_pos :
    t31DFA.δ 0 2 = 2 := by decide

theorem sanity_t31DFA_neg :
    t31DFA.δ 0 2 ≠ 0 := by decide

-- 76. t32DFA
theorem sanity_t32DFA_pos :
    t32DFA.δ 1 0 = 2 := by decide

theorem sanity_t32DFA_neg :
    t32DFA.δ 1 0 ≠ 0 := by decide

-- 77. cpr4DFA
theorem sanity_cpr4DFA_pos :
    cpr4DFA.δ 1 false = 2 := by decide

theorem sanity_cpr4DFA_neg :
    cpr4DFA.δ 1 false ≠ 0 := by decide

-- 78. t41DFA
theorem sanity_t41DFA_pos :
    t41DFA.δ 2 0 = 3 := by decide

theorem sanity_t41DFA_neg :
    t41DFA.δ 2 0 ≠ 0 := by decide

-- 79. t42DFA
theorem sanity_t42DFA_pos :
    t42DFA.δ 0 2 = 3 := by decide

theorem sanity_t42DFA_neg :
    t42DFA.δ 0 2 ≠ 0 := by decide

-- 80. roman5DFA
theorem sanity_roman5DFA_pos :
    roman5DFA.δ 0 2 = 3 := by decide

theorem sanity_roman5DFA_neg :
    roman5DFA.δ 0 2 ≠ 0 := by decide

end DefinitionTests

end CernyAutomata
