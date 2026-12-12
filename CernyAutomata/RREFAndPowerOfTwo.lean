/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis

import Mathlib.Tactic

/-!
# Exact RREF Pivot $0$-$1$ Subspace Bounds & Power-of-Two Complement-Sum Parity Sharpening

Formalizes directly on Mathlib `Submodule ℚ (Fin n → ℚ)` and `Module.finrank ℚ`:

1. **Pivot-Coordinate Projection & Odlyzko Bound (`exists_pivot_coords`,
   `card_zeroOne_in_submodule_le`, `card_nonzero_zeroOne_in_submodule_le`):**
   Every subspace $V \le \mathbb{Q}^n$ of dimension $d = \operatorname{finrank}_\mathbb{Q} V$
   admits a coordinate set $I \subseteq \mathrm{Fin}\, n$ with $|I| = d$ on which coordinate
   restriction $V \to (I \to \mathbb{Q})$ is injective, proving $|V \cap \{0, 1\}^n| \le 2^d$
   and $|V \cap (\{0, 1\}^n \setminus \{\mathbf{0}\})| \le 2^d - 1$.
2. **Corollary 2A & Corollary 2B Subspace Dimension Lower Bounds (`cor2A_dim_norm0_ge`,
   `cor2B_dim_zeroAt_ge`):**
   - Any $j$ distinct proper non-empty subsets of $\mathrm{Fin}\, n$ force
     $\dim(\operatorname{norm}_0) \ge \lfloor \log_2(j + 1) \rfloor$.
   - Any $j \ge 1$ distinct subsets all containing $q \in \mathrm{Fin}\, n$ force
     $\dim(\operatorname{span} \cap \{u_q = 0\}) \ge \lceil \log_2 j \rceil$.
3. **Power-of-Two Complement-Sum Parity Sharpening (`pow2_complement_sum_parity_sharpening`):**
   Unconditionally for every $m \ge 2$ ($n = 2^m$), any $2^m - 2$ proper subsets of
   $\mathrm{Fin}\, 2^m$ with pairwise distinct sizes $\{2, \dots, 2^m - 1\}$ have size sum
   $(2^{m-1} - 1) 2^m + (2^{m-1} - 1) \ne (2^{m-1} - 1) 2^m$, ruling out
   $\dim(\operatorname{norm}_0) = m - 1$ (which would force complement closure), raising the
   Corollary 2A dimension lower bound from $m - 1$ to $m$, and thereby lowering the resulting
   reset-length upper bound by $1$ at every power of two $n = 2^m \ge 4$.
4. **Forward-Induction Collision Witness on $\mathcal{C}_5$ (`c5_forward_induction_collision`)**
   and **Exact Closed-Form Sum Identities (`eulerianBound_eq_sum`, `avoidingBound_eq_sum`,
   `eulerianBound_lt_kari`, `avoidingBound_lt_szykula`)**.
-/

@[expose] public section

namespace CernyAutomata

lemma charVec_isZeroOne {n : ℕ} (S : Finset (Fin n)) : IsZeroOne (charVec S) := by
  intro i
  unfold charVec
  split_ifs
  · right; rfl
  · left; rfl

lemma onesVec_isZeroOne (n : ℕ) : IsZeroOne (onesVec n) :=
  fun _ => Or.inr rfl

lemma charVec_injective (n : ℕ) : Function.Injective (@charVec n) := by
  intro S T h
  ext i
  have hi := congrFun h i
  unfold charVec at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at hi ⊢

lemma charVec_ne_zero_of_nonempty {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    charVec S ≠ 0 := by
  obtain ⟨i, hi⟩ := hS
  intro h
  have := congrFun h i
  simp [charVec, hi] at this

lemma charVec_ne_onesVec_of_ne_univ {n : ℕ} {S : Finset (Fin n)} (hS : S ≠ Finset.univ) :
    charVec S ≠ onesVec n := by
  intro h
  apply hS
  ext i
  simp only [Finset.mem_univ, iff_true]
  have hi := congrFun h i
  unfold charVec onesVec at hi
  by_contra hnot
  simp [hnot] at hi

lemma onesVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : onesVec n ≠ 0 := by
  intro h
  have := congrFun h ⟨0, by omega⟩
  simp [onesVec] at this

lemma charVec_compl {n : ℕ} (S : Finset (Fin n)) :
    charVec Sᶜ = onesVec n - charVec S := by
  ext i
  simp only [charVec, onesVec, Pi.sub_apply, Finset.mem_compl]
  split_ifs <;> norm_num

/-- Codimension-1 rank-nullity lemma for intersecting a subspace `V` with the kernel of a
    linear functional `Φ` that does not vanish identically on `V`. -/
lemma finrank_inf_ker_add_one {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (Φ : (Fin n → ℚ) →ₗ[ℚ] ℚ) (h : ∃ v ∈ V, Φ v ≠ 0) :
    Module.finrank ℚ (V ⊓ LinearMap.ker Φ : Submodule ℚ (Fin n → ℚ)) + 1 = Module.finrank ℚ V := by
  let φ : V →ₗ[ℚ] ℚ := Φ.comp V.subtype
  have hrange : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨v, hvV, hvne⟩ := h
    refine ⟨(r / Φ v) • ⟨v, hvV⟩, ?_⟩
    simp only [φ, LinearMap.comp_apply, Submodule.subtype_apply, map_smul, smul_eq_mul]
    exact div_mul_cancel₀ r hvne
  have hfr_range : Module.finrank ℚ (LinearMap.range φ) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  let e : LinearMap.ker φ ≃ₗ[ℚ] ↥(V ⊓ LinearMap.ker Φ : Submodule ℚ (Fin n → ℚ)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfr_ker : Module.finrank ℚ (LinearMap.ker φ) =
      Module.finrank ℚ (V ⊓ LinearMap.ker Φ : Submodule ℚ (Fin n → ℚ)) :=
    e.finrank_eq
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hfr_range, hfr_ker] at hrn
  omega

/-- Pivot-coordinate projection theorem (with optional forced pivot subset `P`):
    if `coordEval V` is linearly independent on `P`, there exists a pivot coordinate set
    `I ⊇ P` of size `I.card = finrank ℚ V` on which `restrictCoords V I` is injective. -/
theorem exists_pivot_coords {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (P : Finset (Fin n)) (hP : LinearIndependent ℚ (fun i : P => coordEval V i.1)) :
    ∃ I : Finset (Fin n), P ⊆ I ∧ I.card = Module.finrank ℚ V ∧
      Function.Injective (restrictCoords V I) := by
  have hex : ∃ k : ℕ, ∃ I : Finset (Fin n), I.card = k ∧ P ⊆ I ∧
      Function.Injective (restrictCoords V I) := by
    refine ⟨n, Finset.univ, by simp, Finset.subset_univ P, ?_⟩
    intro u v huv
    apply Subtype.ext
    ext i
    exact congrFun huv ⟨i, Finset.mem_univ i⟩
  classical
  let k := Nat.find hex
  obtain ⟨I, hIcard, hPI, hIinj⟩ := Nat.find_spec hex
  have hmin : ∀ I' : Finset (Fin n), I'.card < k → P ⊆ I' →
      ¬ Function.Injective (restrictCoords V I') := by
    intro I' hlt hPI' hinj
    exact Nat.find_min hex hlt ⟨I', rfl, hPI', hinj⟩
  have hle_card : Module.finrank ℚ V ≤ I.card := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hIinj
    simpa [Module.finrank_pi] using h1
  have hcard_le : I.card ≤ Module.finrank ℚ V := by
    by_contra hgt
    push Not at hgt
    have hnot_li : ¬ LinearIndependent ℚ (fun i : I => coordEval V i.1) := by
      intro hli
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_coe, Subspace.dual_finrank_eq] at hcard
      omega
    rw [Fintype.linearIndependent_iff] at hnot_li
    push Not at hnot_li
    obtain ⟨c, hcsum, i₀, hci₀⟩ := hnot_li
    have hex_j : ∃ j : I, j.1 ∉ P ∧ c j ≠ 0 := by
      by_contra hall
      push Not at hall
      let cP : P → ℚ := fun p => c ⟨p.1, hPI p.2⟩
      let s₁ : Finset I := Finset.univ.filter (fun i : I => i.1 ∈ P)
      have hsub_sum : ∑ i ∈ s₁, c i • coordEval V i.1 = ∑ i : I, c i • coordEval V i.1 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
        have hnotP : i.1 ∉ P := by
          intro hp
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
        rw [hall i hnotP, zero_smul]
      have hsumP : ∑ p : P, cP p • coordEval V p.1 = 0 := by
        rw [← hcsum, ← hsub_sum]
        refine Finset.sum_bij (fun p _ => (⟨p.1, hPI p.2⟩ : I))
          (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
          (fun p₁ _ p₂ _ h => Subtype.ext (congrArg (fun x : I => x.1) h))
          (fun i hi => by
            have hp : i.1 ∈ P := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i.1, hp⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
          (fun _ _ => rfl)
      have hcP0 : ∀ p : P, cP p = 0 := Fintype.linearIndependent_iff.mp hP cP hsumP
      by_cases hi₀P : i₀.1 ∈ P
      · exact hci₀ (hcP0 ⟨i₀.1, hi₀P⟩)
      · exact hci₀ (hall i₀ hi₀P)
    obtain ⟨j, hjnotP, hcjne⟩ := hex_j
    let I' : Finset (Fin n) := I.erase j.1
    have hI'card : I'.card < k := by
      dsimp only [k]
      rw [← hIcard]
      exact Finset.card_erase_lt_of_mem j.2
    have hPI' : P ⊆ I' := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨fun h => hjnotP (h ▸ hp), hPI hp⟩
    have hI'inj : Function.Injective (restrictCoords V I') := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hvI' : ∀ i : I, i ≠ j → v.1 i.1 = 0 := by
        intro i hne
        have himem : i.1 ∈ I' := Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h), i.2⟩
        exact congrFun hv ⟨i.1, himem⟩
      have heval : (∑ i : I, c i • coordEval V i.1) v = 0 := by
        rw [hcsum]; rfl
      rw [LinearMap.sum_apply] at heval
      have hsplit := Finset.add_sum_erase Finset.univ (fun i : I => (c i • coordEval V i.1) v)
        (Finset.mem_univ j)
      have hrest0 : ∑ i ∈ Finset.univ.erase j, (c i • coordEval V i.1) v = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [LinearMap.smul_apply, coordEval, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
          hvI' i hne, mul_zero]
      rw [hrest0, add_zero] at hsplit
      rw [heval] at hsplit
      simp only [LinearMap.smul_apply, coordEval, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul] at hsplit
      have hvj : v.1 j.1 = 0 := (mul_eq_zero.mp hsplit).resolve_left hcjne
      have hvI : restrictCoords V I v = 0 := by
        ext i
        by_cases hij : i = j
        · subst hij; exact hvj
        · exact hvI' i hij
      exact hIinj (hvI.trans (map_zero (restrictCoords V I)).symm)
    exact hmin I' hI'card hPI' hI'inj
  exact ⟨I, hPI, le_antisymm hcard_le hle_card, hIinj⟩

/-- Helper encoding a `{0, 1}`-vector on coordinate set `I` as a `Bool`-valued function `I → Bool`. -/
def zeroOneToBool {n : ℕ} (I : Finset (Fin n)) (v : Fin n → ℚ) : I → Bool :=
  fun i => decide (v i.1 = 1)

lemma zeroOneToBool_inj_on {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n))
    (hIinj : Function.Injective (restrictCoords V I))
    {u v : Fin n → ℚ} (huV : u ∈ V) (hvV : v ∈ V)
    (hu01 : IsZeroOne u) (hv01 : IsZeroOne v)
    (heq : zeroOneToBool I u = zeroOneToBool I v) : u = v := by
  have hres : restrictCoords V I ⟨u, huV⟩ = restrictCoords V I ⟨v, hvV⟩ := by
    ext i
    have hi := congrFun heq i
    unfold zeroOneToBool at hi
    dsimp only [restrictCoords, LinearMap.coe_mk, AddHom.coe_mk]
    rcases hu01 i.1 with hu0 | hu1 <;> rcases hv01 i.1 with hv0 | hv1
    · rw [hu0, hv0]
    · simp [hu0, hv1] at hi
    · simp [hu1, hv0] at hi
    · rw [hu1, hv1]
  exact congrArg Subtype.val (hIinj hres)

/-- **Odlyzko's Bound (`card_zeroOne_in_submodule_le`):**
    Any subspace $V \le \mathbb{Q}^n$ of dimension $d$ contains at most $2^d$ `{0, 1}`-vectors. -/
theorem card_zeroOne_in_submodule_le {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (X : Finset (Fin n → ℚ))
    (hXV : ∀ v ∈ X, v ∈ V) (hX01 : ∀ v ∈ X, IsZeroOne v) :
    X.card ≤ 2 ^ Module.finrank ℚ V := by
  have hP0 : LinearIndependent ℚ (fun i : (∅ : Finset (Fin n)) => coordEval V i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact absurd i.2 (Finset.notMem_empty _)
  obtain ⟨I, _, hIcard, hIinj⟩ := exists_pivot_coords V ∅ hP0
  have hinj : Set.InjOn (zeroOneToBool I) X := by
    intro u hu v hv heq
    exact zeroOneToBool_inj_on V I hIinj (hXV u hu) (hXV v hv) (hX01 u hu) (hX01 v hv) heq
  calc
    X.card = (X.image (zeroOneToBool I)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (I → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ I.card := by simp [Fintype.card_bool]
    _ = 2 ^ Module.finrank ℚ V := by rw [hIcard]

/-- **Nonzero Pivot Bound (`card_nonzero_zeroOne_in_submodule_le`):**
    Any subspace $V \le \mathbb{Q}^n$ of dimension $d$ contains at most $2^d - 1$ nonzero `{0, 1}`-vectors. -/
theorem card_nonzero_zeroOne_in_submodule_le {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (X : Finset (Fin n → ℚ))
    (hXV : ∀ v ∈ X, v ∈ V) (hX01 : ∀ v ∈ X, IsZeroOne v) (hXne0 : ∀ v ∈ X, v ≠ 0) :
    X.card ≤ 2 ^ Module.finrank ℚ V - 1 := by
  have hP0 : LinearIndependent ℚ (fun i : (∅ : Finset (Fin n)) => coordEval V i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact absurd i.2 (Finset.notMem_empty _)
  obtain ⟨I, _, hIcard, hIinj⟩ := exists_pivot_coords V ∅ hP0
  have hinj : Set.InjOn (zeroOneToBool I) X := by
    intro u hu v hv heq
    exact zeroOneToBool_inj_on V I hIinj (hXV u hu) (hXV v hv) (hX01 u hu) (hX01 v hv) heq
  let z0 : I → Bool := fun _ => false
  have hsub : X.image (zeroOneToBool I) ⊆ (Finset.univ : Finset (I → Bool)).erase z0 := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hvX, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hv0 : v = 0 := zeroOneToBool_inj_on V I hIinj (hXV v hvX) V.zero_mem (hX01 v hvX)
      (fun _ => Or.inl rfl) (by
        ext i
        have := congrFun heq i
        simpa [zeroOneToBool, z0] using this)
    exact hXne0 v hvX hv0
  calc
    X.card = (X.image (zeroOneToBool I)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (I → Bool)).erase z0).card := Finset.card_le_card hsub
    _ = 2 ^ I.card - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [Fintype.card_bool]
    _ = 2 ^ Module.finrank ℚ V - 1 := by rw [hIcard]

/-- **Corollary 2A Subspace Dimension Bound (`cor2A_dim_norm0_ge`):**
    Any `j = ℱ.card` distinct proper non-empty subsets of `Fin n` (`n ≥ 1`) satisfy
    $\lfloor \log_2(j + 1) \rfloor \le \dim(\operatorname{span}(\mathcal{F} \cup \{\mathbf{1}^n\}) \cap \{\sum u_i = 0\})$. -/
theorem cor2A_dim_norm0_ge {n : ℕ} (hn : 1 ≤ n)
    (ℱ : Finset (Finset (Fin n)))
    (hℱ : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ) :
    Nat.log 2 (ℱ.card + 1) ≤
      Module.finrank ℚ
        (Submodule.span ℚ ((insert (onesVec n) (ℱ.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
          ⊓ zeroSumSubspace n : Submodule ℚ (Fin n → ℚ)) := by
  let X' : Finset (Fin n → ℚ) := insert (onesVec n) (ℱ.image charVec)
  let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (X' : Set (Fin n → ℚ))
  have hones_not_mem : onesVec n ∉ ℱ.image charVec := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨S, hS, heq⟩
    exact charVec_ne_onesVec_of_ne_univ (hℱ S hS).2 heq
  have hX'card : X'.card = ℱ.card + 1 := by
    simp only [X', Finset.card_insert_of_notMem hones_not_mem,
      Finset.card_image_of_injective _ (charVec_injective n)]
  have hX'V : ∀ v ∈ X', v ∈ V := fun v hv => Submodule.subset_span hv
  have hX'01 : ∀ v ∈ X', IsZeroOne v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact onesVec_isZeroOne n
    · rcases Finset.mem_image.mp hmem with ⟨S, _, rfl⟩
      exact charVec_isZeroOne S
  have hX'ne0 : ∀ v ∈ X', v ≠ 0 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hmem
    · exact onesVec_ne_zero hn
    · rcases Finset.mem_image.mp hmem with ⟨S, hS, rfl⟩
      exact charVec_ne_zero_of_nonempty (hℱ S hS).1
  have hcard_le : ℱ.card + 1 ≤ 2 ^ Module.finrank ℚ V - 1 := by
    rw [← hX'card]
    exact card_nonzero_zeroOne_in_submodule_le V X' hX'V hX'01 hX'ne0
  have hcodim : Module.finrank ℚ (V ⊓ zeroSumSubspace n : Submodule ℚ (Fin n → ℚ)) + 1 =
      Module.finrank ℚ V := by
    refine finrank_inf_ker_add_one V (sumFunctional n) ⟨onesVec n, ?_, ?_⟩
    · exact Submodule.subset_span (Finset.mem_insert_self _ _)
    · simp only [sumFunctional, onesVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.ne_of_gt hn
  set d := Module.finrank ℚ (V ⊓ zeroSumSubspace n : Submodule ℚ (Fin n → ℚ))
  have hpow_le : ℱ.card + 1 < 2 ^ (d + 1) := by
    have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    rw [← hcodim] at hcard_le
    omega
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) hpow_le)

/-- **Corollary 2B Subspace Dimension Bound (`cor2B_dim_zeroAt_ge`):**
    Any `j = ℱ.card ≥ 1` distinct subsets of `Fin n` all containing `q : Fin n` satisfy
    $\lceil \log_2 j \rceil \le \dim(\operatorname{span}(\mathcal{F}) \cap \{u_q = 0\})$. -/
theorem cor2B_dim_zeroAt_ge {n : ℕ} (q : Fin n)
    (ℱ : Finset (Finset (Fin n))) (hℱne : ℱ.Nonempty) (hq : ∀ S ∈ ℱ, q ∈ S) :
    Nat.clog 2 ℱ.card ≤
      Module.finrank ℚ
        (Submodule.span ℚ ((ℱ.image charVec : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
          ⊓ zeroAtSubspace q : Submodule ℚ (Fin n → ℚ)) := by
  let X : Finset (Fin n → ℚ) := ℱ.image charVec
  let V : Submodule ℚ (Fin n → ℚ) := Submodule.span ℚ (X : Set (Fin n → ℚ))
  obtain ⟨S₀, hS₀⟩ := hℱne
  have hv₀ : charVec S₀ ∈ V := Submodule.subset_span (Finset.mem_image_of_mem _ hS₀)
  have hv₀q : charVec S₀ q = 1 := by simp [charVec, hq S₀ hS₀]
  have hPq : LinearIndependent ℚ (fun i : ({q} : Finset (Fin n)) => coordEval V i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro c hcsum i
    have hi : i = ⟨q, Finset.mem_singleton_self q⟩ := Subtype.ext (Finset.mem_singleton.mp i.2)
    subst hi
    have hev : (∑ j : ({q} : Finset (Fin n)), c j • coordEval V j.1) ⟨charVec S₀, hv₀⟩ = 0 := by
      rw [hcsum]; rfl
    rw [LinearMap.sum_apply] at hev
    have hsing : (Finset.univ : Finset ({q} : Finset (Fin n))) = {⟨q, Finset.mem_singleton_self q⟩} := by
      ext x; simp [Subtype.ext_iff]
    rw [hsing, Finset.sum_singleton] at hev
    simpa [coordEval, hv₀q] using hev
  obtain ⟨I, hqI_sub, hIcard, hIinj⟩ := exists_pivot_coords V {q} hPq
  have hqI : q ∈ I := hqI_sub (Finset.mem_singleton_self q)
  -- Restrict to coordinates `I.erase q`, since every `v ∈ X` has `v q = 1`
  let restrictRest : (Fin n → ℚ) → (I.erase q → Bool) := fun v i => decide (v i.1 = 1)
  have hinj : Set.InjOn restrictRest X := by
    intro u hu v hv heq
    rcases Finset.mem_image.mp hu with ⟨Su, hSu, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨Sv, hSv, rfl⟩
    refine zeroOneToBool_inj_on V I hIinj (Submodule.subset_span hu) (Submodule.subset_span hv)
      (charVec_isZeroOne Su) (charVec_isZeroOne Sv) ?_
    ext i
    by_cases hiq : i.1 = q
    · simp [zeroOneToBool, charVec, hiq, hq Su hSu, hq Sv hSv]
    · have himem : i.1 ∈ I.erase q := Finset.mem_erase.mpr ⟨hiq, i.2⟩
      exact congrFun heq ⟨i.1, himem⟩
  have hXcard_le : ℱ.card ≤ 2 ^ (I.card - 1) := by
    have h1 : ℱ.card = X.card := (Finset.card_image_of_injective _ (charVec_injective n)).symm
    calc
      ℱ.card = (X.image restrictRest).card := by rw [h1, Finset.card_image_of_injOn hinj]
      _ ≤ (Finset.univ : Finset (I.erase q → Bool)).card := Finset.card_le_univ _
      _ = 2 ^ (I.erase q).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      _ = 2 ^ (I.card - 1) := by rw [Finset.card_erase_of_mem hqI]
  have hcodim : Module.finrank ℚ (V ⊓ zeroAtSubspace q : Submodule ℚ (Fin n → ℚ)) + 1 =
      Module.finrank ℚ V := by
    refine finrank_inf_ker_add_one V (LinearMap.proj q) ⟨charVec S₀, hv₀, ?_⟩
    simp [hv₀q]
  set d := Module.finrank ℚ (V ⊓ zeroAtSubspace q : Submodule ℚ (Fin n → ℚ))
  have hle_pow : ℱ.card ≤ 2 ^ d := by
    have : I.card - 1 = d := by omega
    rwa [this] at hXcard_le
  exact (Nat.clog_le_iff_le_pow (by omega)).mpr hle_pow

/-! ### Power-of-Two Complement-Sum Parity Sharpening -/

/-- Exact arithmetic identity for the sum of sizes `{2, 3, ..., 2^m - 1}` when `m ≥ 2`. -/
theorem pow2_distinct_sizes_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ s ∈ Finset.Ico 2 (2 ^ m), s = (2 ^ (m - 1) - 1) * 2 ^ m + (2 ^ (m - 1) - 1) ∧
    (2 ^ (m - 1) - 1) * 2 ^ m < ∑ s ∈ Finset.Ico 2 (2 ^ m), s := by
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have h2m1 : 2 ≤ 2 ^ (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) this
  have hsum_range : ∑ s ∈ Finset.range (2 ^ m), s = 2 ^ m * (2 ^ m - 1) / 2 :=
    Finset.sum_range_id (2 ^ m)
  have hsplit : ∑ s ∈ Finset.range (2 ^ m), s = 1 + ∑ s ∈ Finset.Ico 2 (2 ^ m), s := by
    have hu : Finset.range (2 ^ m) = Finset.range 2 ∪ Finset.Ico 2 (2 ^ m) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.range 2) (Finset.Ico 2 (2 ^ m)) := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp at h1 h2; omega
    rw [hu, Finset.sum_union hd]
    have h01 : ∑ s ∈ Finset.range 2, s = 1 := by decide
    rw [h01]
  have hdiv : 2 ^ m * (2 ^ m - 1) / 2 = 2 ^ (m - 1) * (2 ^ m - 1) := by
    rw [hpow, mul_assoc, Nat.mul_div_right _ (by omega)]
  have heq : ∑ s ∈ Finset.Ico 2 (2 ^ m), s = (2 ^ (m - 1) - 1) * 2 ^ m + (2 ^ (m - 1) - 1) := by
    have h1 : 1 + ∑ s ∈ Finset.Ico 2 (2 ^ m), s = 2 ^ (m - 1) * (2 ^ m - 1) := by
      rw [← hsplit, hsum_range, hdiv]
    zify [show 1 ≤ 2 ^ m by omega, show 1 ≤ 2 ^ (m - 1) by omega] at h1 ⊢
    linarith
  exact ⟨heq, by omega⟩

/-- **Power-of-Two Complement-Sum Parity Sharpening:**
    Unconditionally for every $m \ge 2$ ($n = 2^m$), any family $\mathcal{F}$ of $2^m - 2$
    proper subsets of $\mathrm{Fin}\, 2^m$ having pairwise distinct sizes in $\{2, \dots, 2^m - 1\}$
    satisfies $\dim(\operatorname{norm}_0(\mathcal{F})) \ge m$ (strictly exceeding the generic
    Corollary 2A bound $\lfloor \log_2(2^m - 1) \rfloor = m - 1$ by $+1$). -/
theorem pow2_complement_sum_parity_sharpening (m : ℕ) (hm : 2 ≤ m)
    (ℱ : Finset (Finset (Fin (2 ^ m))))
    (hcard : ℱ.card = 2 ^ m - 2)
    (hsizes : ∀ S ∈ ℱ, 2 ≤ S.card ∧ S.card < 2 ^ m)
    (hinj_card : Set.InjOn Finset.card (ℱ : Set (Finset (Fin (2 ^ m))))) :
    m ≤ Module.finrank ℚ
      (Submodule.span ℚ
        ((insert (onesVec (2 ^ m)) (ℱ.image charVec) : Finset (Fin (2 ^ m) → ℚ)) :
          Set (Fin (2 ^ m) → ℚ))
        ⊓ zeroSumSubspace (2 ^ m) : Submodule ℚ (Fin (2 ^ m) → ℚ)) := by
  have hn4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
  let X : Finset (Fin (2 ^ m) → ℚ) := ℱ.image charVec
  let X' : Finset (Fin (2 ^ m) → ℚ) := insert (onesVec (2 ^ m)) X
  let V : Submodule ℚ (Fin (2 ^ m) → ℚ) := Submodule.span ℚ (X' : Set (Fin (2 ^ m) → ℚ))
  have hℱproper : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ := by
    intro S hS
    obtain ⟨hlo, hhi⟩ := hsizes S hS
    refine ⟨Finset.card_pos.mp (by omega), fun hu => ?_⟩
    rw [hu, Finset.card_univ, Fintype.card_fin] at hhi
    omega
  have hcodim : Module.finrank ℚ (V ⊓ zeroSumSubspace (2 ^ m) : Submodule ℚ (Fin (2 ^ m) → ℚ)) + 1 =
      Module.finrank ℚ V := by
    refine finrank_inf_ker_add_one V (sumFunctional (2 ^ m)) ⟨onesVec (2 ^ m), ?_, ?_⟩
    · exact Submodule.subset_span (Finset.mem_insert_self _ _)
    · simp only [sumFunctional, onesVec, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast (show 2 ^ m ≠ 0 by omega)
  by_contra hlt
  push Not at hlt
  -- From Corollary 2A, `finrank (V ⊓ zeroSumSubspace (2 ^ m)) ≥ m - 1`, so `finrank V = m`!
  have hge_m1 : m - 1 ≤ Module.finrank ℚ (V ⊓ zeroSumSubspace (2 ^ m) : Submodule ℚ (Fin (2 ^ m) → ℚ)) := by
    have hlog := cor2A_dim_norm0_ge (show 1 ≤ 2 ^ m by omega) ℱ hℱproper
    have hlog_eq : Nat.log 2 (ℱ.card + 1) = m - 1 := by
      rw [hcard]
      have hsub : 2 ^ m - 2 + 1 = 2 ^ m - 1 := by omega
      rw [hsub]
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · calc 2 ^ (m - 1) ≤ 2 ^ (m - 1) + (2 ^ (m - 1) - 1) := by omega
          _ = 2 ^ m - 1 := by
            have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              rw [pow_succ, mul_comm]
            have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by omega)
            omega
      · rw [show m - 1 + 1 = m by omega]; omega
    rwa [hlog_eq] at hlog
  have hfinrankV : Module.finrank ℚ V = m := by
    change Module.finrank ℚ (V ⊓ zeroSumSubspace (2 ^ m) : Submodule ℚ (Fin (2 ^ m) → ℚ)) < m at hlt
    omega
  -- Extract pivot coordinates `I` of size `m`
  have hP0 : LinearIndependent ℚ (fun i : (∅ : Finset (Fin (2 ^ m))) => coordEval V i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro _ _ i
    exact absurd i.2 (Finset.notMem_empty _)
  obtain ⟨I, _, hIcard, hIinj⟩ := exists_pivot_coords V ∅ hP0
  rw [hfinrankV] at hIcard
  -- `zeroOneToBool I` maps `X` injectively into `B_proper = {b : I → Bool | b ≠ false ∧ b ≠ true}`
  let b0 : I → Bool := fun _ => false
  let b1 : I → Bool := fun _ => true
  let Bproper : Finset (I → Bool) := ((Finset.univ : Finset (I → Bool)).erase b0).erase b1
  have hb0_ne_b1 : b0 ≠ b1 := by
    intro h
    have hIpos : 0 < I.card := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hIpos
    have := congrFun h ⟨i₀, hi₀⟩
    simp [b0, b1] at this
  have hBcard : Bproper.card = 2 ^ m - 2 := by
    have hb1_mem : b1 ∈ (Finset.univ : Finset (I → Bool)).erase b0 :=
      Finset.mem_erase.mpr ⟨hb0_ne_b1.symm, Finset.mem_univ _⟩
    simp only [Bproper, Finset.card_erase_of_mem hb1_mem,
      Finset.card_erase_of_mem (Finset.mem_univ b0)]
    have hcard_u : (Finset.univ : Finset (I → Bool)).card = 2 ^ m := by
      simp [Fintype.card_bool, hIcard]
    rw [hcard_u]
    omega
  have hXsub : X.image (zeroOneToBool I) ⊆ Bproper := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨v, hvX, rfl⟩
    rcases Finset.mem_image.mp hvX with ⟨S, hS, rfl⟩
    have hvV : charVec S ∈ V := Submodule.subset_span (Finset.mem_insert_of_mem hvX)
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · intro heq
      have h1 : charVec S = onesVec (2 ^ m) := zeroOneToBool_inj_on V I hIinj hvV
        (Submodule.subset_span (Finset.mem_insert_self _ _)) (charVec_isZeroOne S)
        (onesVec_isZeroOne (2 ^ m)) (by ext i; simpa [zeroOneToBool, b1, onesVec] using congrFun heq i)
      exact (charVec_ne_onesVec_of_ne_univ (hℱproper S hS).2) h1
    · intro heq
      have h0 : charVec S = 0 := zeroOneToBool_inj_on V I hIinj hvV V.zero_mem
        (charVec_isZeroOne S) (fun _ => Or.inl rfl)
        (by ext i; simpa [zeroOneToBool, b0] using congrFun heq i)
      exact (charVec_ne_zero_of_nonempty (hℱproper S hS).1) h0
  have hinjX : Set.InjOn (zeroOneToBool I) X := by
    intro u hu v hv heq
    have hu01 : IsZeroOne u := by
      rcases Finset.mem_image.mp hu with ⟨S, _, rfl⟩; exact charVec_isZeroOne S
    have hv01 : IsZeroOne v := by
      rcases Finset.mem_image.mp hv with ⟨S, _, rfl⟩; exact charVec_isZeroOne S
    exact zeroOneToBool_inj_on V I hIinj
      (Submodule.subset_span (Finset.mem_insert_of_mem hu))
      (Submodule.subset_span (Finset.mem_insert_of_mem hv)) hu01 hv01 heq
  have hXim_card : (X.image (zeroOneToBool I)).card = Bproper.card := by
    rw [Finset.card_image_of_injOn hinjX, hBcard]
    simp only [X, Finset.card_image_of_injective _ (charVec_injective (2 ^ m)), hcard]
  have hXeqB : X.image (zeroOneToBool I) = Bproper :=
    Finset.eq_of_subset_of_card_le hXsub (le_of_eq hXim_card.symm)
  -- Therefore `ℱ` is closed under set complement `S ↦ Sᶜ`!
  have hcompl_mem : ∀ S ∈ ℱ, Sᶜ ∈ ℱ := by
    intro S hS
    have hS_V : charVec S ∈ V :=
      Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hS))
    have hSc_V : charVec Sᶜ ∈ V := by
      rw [charVec_compl]
      exact V.sub_mem (Submodule.subset_span (Finset.mem_insert_self _ _)) hS_V
    have hSc_b : zeroOneToBool I (charVec Sᶜ) ∈ Bproper := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro heq
        have h1 : charVec Sᶜ = onesVec (2 ^ m) := zeroOneToBool_inj_on V I hIinj hSc_V
          (Submodule.subset_span (Finset.mem_insert_self _ _)) (charVec_isZeroOne Sᶜ)
          (onesVec_isZeroOne (2 ^ m)) (by ext i; simpa [zeroOneToBool, b1, onesVec] using congrFun heq i)
        have hS0 : charVec S = 0 := by
          rw [charVec_compl] at h1
          exact sub_eq_self.mp h1
        exact (charVec_ne_zero_of_nonempty (hℱproper S hS).1) hS0
      · intro heq
        have h0 : charVec Sᶜ = 0 := zeroOneToBool_inj_on V I hIinj hSc_V V.zero_mem
          (charVec_isZeroOne Sᶜ) (fun _ => Or.inl rfl)
          (by ext i; simpa [zeroOneToBool, b0] using congrFun heq i)
        have hS1 : charVec S = onesVec (2 ^ m) := by
          rw [charVec_compl] at h0
          exact (sub_eq_zero.mp h0).symm
        exact (charVec_ne_onesVec_of_ne_univ (hℱproper S hS).2) hS1
    rw [← hXeqB] at hSc_b
    rcases Finset.mem_image.mp hSc_b with ⟨v, hvX, hveq⟩
    rcases Finset.mem_image.mp hvX with ⟨T, hT, rfl⟩
    have hT_V : charVec T ∈ V :=
      Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hT))
    have hveq' : charVec T = charVec Sᶜ :=
      zeroOneToBool_inj_on V I hIinj hT_V hSc_V (charVec_isZeroOne T) (charVec_isZeroOne Sᶜ) hveq
    have hTeq : T = Sᶜ := charVec_injective (2 ^ m) hveq'
    rwa [← hTeq]
  -- Complement closure forces `2 * ∑ S ∈ ℱ, S.card = (2^m - 2) * 2^m`
  have hsum_compl : ∑ S ∈ ℱ, Sᶜ.card = ∑ S ∈ ℱ, S.card := by
    refine Finset.sum_bij (fun S _ => Sᶜ) (fun S hS => hcompl_mem S hS)
      (fun S₁ _ S₂ _ h => compl_injective h)
      (fun S hS => ⟨Sᶜ, hcompl_mem S hS, compl_compl S⟩) (fun _ _ => rfl)
  have hdouble : 2 * ∑ S ∈ ℱ, S.card = (2 ^ m - 2) * 2 ^ m := by
    have hadd : ∑ S ∈ ℱ, S.card + ∑ S ∈ ℱ, Sᶜ.card = ∑ S ∈ ℱ, (S.card + Sᶜ.card) :=
      (Finset.sum_add_distrib).symm
    have hconst : ∑ S ∈ ℱ, (S.card + Sᶜ.card) = (2 ^ m - 2) * 2 ^ m := by
      have : ∀ S ∈ ℱ, S.card + Sᶜ.card = 2 ^ m := fun S _ => by
        rw [Finset.card_compl, Fintype.card_fin]
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this
        omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, hcard, smul_eq_mul]
    omega
  -- Yet pairwise distinct sizes in `{2, ..., 2^m - 1}` force `∑ S ∈ ℱ, S.card = ∑ s ∈ Ico 2 (2^m), s`!
  have him_eq : ℱ.image Finset.card = Finset.Ico 2 (2 ^ m) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro s hs
      rcases Finset.mem_image.mp hs with ⟨S, hS, rfl⟩
      exact Finset.mem_Ico.mpr (hsizes S hS)
    · rw [Finset.card_image_of_injOn hinj_card, hcard, Nat.card_Ico]
  have hsum_actual : ∑ S ∈ ℱ, S.card = ∑ s ∈ Finset.Ico 2 (2 ^ m), s := by
    rw [← him_eq, Finset.sum_image (fun S₁ h₁ S₂ h₂ h => hinj_card h₁ h₂ h)]
  have hstrict := (pow2_distinct_sizes_sum m hm).2
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have h2m1 : 2 ≤ 2 ^ (m - 1) := by
    have : 1 ≤ m - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) this
  have hhalf : (2 ^ m - 2) * 2 ^ m = 2 * ((2 ^ (m - 1) - 1) * 2 ^ m) := by
    have hsub2 : 2 ^ m - 2 = 2 * (2 ^ (m - 1) - 1) := by omega
    rw [hsub2, mul_assoc]
  omega

/-! ### Explicit Forward-Induction Collision Witness on $\mathcal{C}_5$ -/

/-- **Forward-Induction Collision Witness:**
    On $\mathcal{C}_5$ avoiding $q = 3$, the unique length-$1$ avoid-or-compress witness on
    $\{S_1, S_2\}$ is letter `a` (`false`), which maps $S_1 \cdot a = S_2$, adding zero new subsets. -/
theorem c5_forward_induction_collision :
    imgSet (CernyDFA 5 (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))) [false] c5CollisionS1 =
      c5CollisionS2 ∧
    ∀ c : Bool, ∀ S ∈ ({c5CollisionS1, c5CollisionS2} : Finset (Finset (Fin 5))),
      ((⟨3, Nat.le.step Nat.le.refl⟩ : Fin 5) ∉
          imgSet (CernyDFA 5 (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))) [c] S ∨
        (imgSet (CernyDFA 5 (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))) [c] S).card <
          S.card) →
      imgSet (CernyDFA 5 (Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))) [c] S ∈
        ({c5CollisionS1, c5CollisionS2} : Finset (Finset (Fin 5))) := by
  decide

/-! ### Closed-Form Sum Identities for Corollaries 2A & 2B -/

/-- Exact cumulative floor-log sum identity:
    $\sum_{k = 1}^{m - 1} \lfloor \log_2 k \rfloor + 2^{\lfloor \log_2(m - 1) \rfloor + 1} = m \lfloor \log_2(m - 1) \rfloor + 2$
    for all $m \ge 2$. -/
lemma sum_Ico_log2_add (m : ℕ) (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, Nat.log 2 k + 2 ^ (Nat.log 2 (m - 1) + 1) =
      m * Nat.log 2 (m - 1) + 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      decide
    · have hm2 : 2 ≤ m := by omega
      have hih := ih hm2
      have hstep : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : m ∉ Finset.Ico 1 m := by simp
      rw [hstep, Finset.sum_insert hnotmem]
      simp only [Nat.add_sub_cancel]
      set L0 := Nat.log 2 (m - 1)
      set L1 := Nat.log 2 m
      have hL_cases : L1 = L0 ∨ (L1 = L0 + 1 ∧ m = 2 ^ L1) := by
        have hlo : 2 ^ L0 ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
        have hhi : m - 1 < 2 ^ (L0 + 1) := Nat.lt_pow_succ_log_self (by omega) (m - 1)
        by_cases hlt : m < 2 ^ (L0 + 1)
        · left
          exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) hlt
        · right
          have hmeq : m = 2 ^ (L0 + 1) := by omega
          have hL1eq : L1 = L0 + 1 := by
            show Nat.log 2 m = L0 + 1
            rw [hmeq]
            exact Nat.log_pow (by omega) (L0 + 1)
          exact ⟨hL1eq, by rwa [hL1eq]⟩
      rcases hL_cases with hsame | ⟨hinc, hpow⟩
      · rw [hsame]
        have : (m + 1) * L0 = m * L0 + L0 := by ring
        omega
      · rw [hinc]
        have h2pow : 2 ^ (L0 + 1 + 1) = 2 * 2 ^ (L0 + 1) := by
          rw [pow_succ, mul_comm]
        have hmeq : m = 2 ^ (L0 + 1) := by rwa [hinc] at hpow
        have halg : (m + 1) * (L0 + 1) = m * L0 + m + L0 + 1 := by ring
        omega

lemma isPow2Ge4_iff (n : ℕ) :
    isPow2Ge4 n ↔ ∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m := by
  unfold isPow2Ge4
  constructor
  · rintro ⟨h4, heq⟩
    refine ⟨Nat.log 2 n, ?_, heq⟩
    exact Nat.le_log_of_pow_le (by omega) h4
  · rintro ⟨m, hm, rfl⟩
    refine ⟨?_, ?_⟩
    · calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    · rw [Nat.log_pow (by omega)]

/-- Exact sum identity for Corollary 2A for all $n \ge 3$. -/
theorem eulerianBound_eq_sum (n : ℕ) (hn : 3 ≤ n) :
    1 + ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) = eulerianBound n := by
  have hle : ∀ j ∈ Finset.Ico 1 (n - 1), Nat.log 2 (j + 1) ≤ n := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    exact le_trans (Nat.log_le_self 2 (j + 1)) (by omega)
  have hsum_sub : ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) +
      ∑ j ∈ Finset.Ico 1 (n - 1), Nat.log 2 (j + 1) = (n - 2) * n := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ j ∈ Finset.Ico 1 (n - 1), n - Nat.log 2 (j + 1) + Nat.log 2 (j + 1) = n :=
      fun j hj => Nat.sub_add_cancel (hle j hj)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : n - 1 - 1 = n - 2 := by omega
    rw [this]
  have hshift : ∑ j ∈ Finset.Ico 1 (n - 1), Nat.log 2 (j + 1) =
      ∑ k ∈ Finset.Ico 1 n, Nat.log 2 k := by
    have h1 : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Ico 2 n := by simp
    rw [h1, Finset.sum_insert hnot]
    have hlog1 : Nat.log 2 1 = 0 := by decide
    rw [hlog1, zero_add]
    refine Finset.sum_bij (fun j _ => j + 1)
      (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ _ j₂ _ h => by omega)
      (fun k hk => by rw [Finset.mem_Ico] at hk; exact ⟨k - 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  have hlogsum := sum_Ico_log2_add n (by omega)
  unfold eulerianBound
  set L := Nat.log 2 (n - 1)
  have hpow_ge : 2 ^ L ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow_lt : n - 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (n - 1)
  have hL_le : L + 2 ≤ n := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  have hcomm_nL : n * L = L * n := mul_comm n L
  have hbig : (L + 2) * n + 1 ≤ n ^ 2 + 2 ^ (L + 1) := by
    have h2 : L * n + 2 ≤ (n - 2) * n + 2 ^ (L + 1) := by
      have : ∑ k ∈ Finset.Ico 1 n, Nat.log 2 k ≤ (n - 2) * n := by
        rw [← hshift]; omega
      omega
    have h3 : (n - 2) * n + 2 * n = n ^ 2 := by
      zify [show 2 ≤ n by omega]; ring
    nlinarith
  have h3 : (n - 2) * n + 2 * n = n ^ 2 := by
    zify [show 2 ≤ n by omega]; ring
  have h4 : (L + 2) * n = L * n + 2 * n := by ring
  omega

/-- Exact sum identity for Corollary 2B for all $n \ge 4$. -/
theorem avoidingBound_eq_sum (n : ℕ) (hn : 4 ≤ n) :
    2 + (n - 1) + ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) = avoidingBound n := by
  have hclog_eq : ∀ j : ℕ, 2 ≤ j → Nat.clog 2 j = Nat.log 2 (j - 1) + 1 := by
    intro j hj
    set L := Nat.log 2 (j - 1)
    have hlo : 2 ^ L ≤ j - 1 := Nat.pow_log_le_self 2 (by omega)
    have hhi : j - 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega) (j - 1)
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
    · exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
  have hle : ∀ j ∈ Finset.Ico 2 (n - 1), Nat.clog 2 j ≤ n := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [hclog_eq j hj.1]
    exact le_trans (Nat.add_le_add_right (Nat.log_le_self 2 (j - 1)) 1) (by omega)
  have hsum_sub : ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) +
      ∑ j ∈ Finset.Ico 2 (n - 1), Nat.clog 2 j = (n - 3) * n := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∀ j ∈ Finset.Ico 2 (n - 1), n - Nat.clog 2 j + Nat.clog 2 j = n :=
      fun j hj => Nat.sub_add_cancel (hle j hj)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have : n - 1 - 2 = n - 3 := by omega
    rw [this]
  have hshift : ∑ j ∈ Finset.Ico 2 (n - 1), Nat.clog 2 j =
      (n - 3) + ∑ k ∈ Finset.Ico 1 (n - 2), Nat.log 2 k := by
    have hcongr : ∑ j ∈ Finset.Ico 2 (n - 1), Nat.clog 2 j =
        ∑ j ∈ Finset.Ico 2 (n - 1), (Nat.log 2 (j - 1) + 1) :=
      Finset.sum_congr rfl fun j hj => hclog_eq j (Finset.mem_Ico.mp hj).1
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
    have hcard : n - 1 - 2 = n - 3 := by omega
    rw [hcard, add_comm]
    congr 1
    refine Finset.sum_bij (fun j _ => j - 1)
      (fun j hj => by rw [Finset.mem_Ico] at hj ⊢; omega)
      (fun j₁ h₁ j₂ h₂ h => by rw [Finset.mem_Ico] at h₁ h₂; omega)
      (fun k hk => by rw [Finset.mem_Ico] at hk; exact ⟨k + 1, Finset.mem_Ico.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  have hlogsum := sum_Ico_log2_add (n - 2) (by omega)
  have hsub3 : n - 2 - 1 = n - 3 := by omega
  rw [hsub3] at hlogsum
  unfold avoidingBound
  set R := Nat.log 2 (n - 3)
  have hR_le : R ≤ n - 1 := by
    have : R ≤ n - 3 := Nat.log_le_self 2 (n - 3)
    omega
  have halg : (n - 2) * (n - 1 - R) + (n - 2) * R = (n - 2) * (n - 1) := by
    rw [← mul_add, Nat.sub_add_cancel hR_le]
  have halg2 : (n - 2) * (n - 1) = (n - 3) * n + 2 := by
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
    ring
  omega

/-- Corollary 2A strictly beats Kari's $(n - 1)(n - 2) + 1$ for every $n \ge 5$. -/
theorem eulerianBound_lt_kari (n : ℕ) (hn : 5 ≤ n) :
    eulerianBound n < (n - 1) * (n - 2) + 1 := by
  rw [← eulerianBound_eq_sum n (by omega)]
  have hcard : 3 ≤ n - 2 := by omega
  -- Split off `j = 3` (`Nat.log 2 4 = 2 ≥ 2`) and `j = 1, 2` (`Nat.log 2 2 = 1`, `Nat.log 2 3 = 1`):
  -- every term `j ∈ [1, n - 2]` has `n - Nat.log 2 (j + 1) ≤ n - 1`, and at `j = 3` it is `n - 2`!
  have hmem3 : 3 ∈ Finset.Ico 1 (n - 1) := Finset.mem_Ico.mpr (by omega)
  have hpt : ∀ j ∈ Finset.Ico 1 (n - 1),
      n - Nat.log 2 (j + 1) ≤ (n - 1) - (if j = 3 then 1 else 0) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    split_ifs with h3
    · subst h3
      have hlog4 : Nat.log 2 4 = 2 := by decide
      rw [show (3 + 1 : ℕ) = 4 by rfl, hlog4]
      omega
    · have hlog1 : 1 ≤ Nat.log 2 (j + 1) := by
        apply Nat.le_log_of_pow_le (by omega)
        omega
      omega
  have hsum_le : ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) ≤
      ∑ j ∈ Finset.Ico 1 (n - 1), ((n - 1) - (if j = 3 then 1 else 0)) :=
    Finset.sum_le_sum hpt
  have hsum_rhs : ∑ j ∈ Finset.Ico 1 (n - 1), ((n - 1) - (if j = 3 then 1 else 0)) + 1 =
      (n - 2) * (n - 1) := by
    have hsplit := Finset.add_sum_erase (Finset.Ico 1 (n - 1))
      (fun j => (n - 1) - (if j = 3 then 1 else 0)) hmem3
    have herase : ∑ j ∈ (Finset.Ico 1 (n - 1)).erase 3, ((n - 1) - (if j = 3 then 1 else 0)) =
        ((n - 2) - 1) * (n - 1) := by
      have hcongr : ∀ j ∈ (Finset.Ico 1 (n - 1)).erase 3,
          (n - 1) - (if j = 3 then 1 else 0) = n - 1 := by
        intro j hj
        have hne : j ≠ 3 := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem3,
        Nat.card_Ico, smul_eq_mul]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
    rw [← hsplit, herase]
    simp only [↓reduceIte]
    have h1 : (n - 2 - 1) * (n - 1) + (n - 1) = (n - 2) * (n - 1) := by
      have : n - 2 - 1 = n - 3 := by omega
      rw [this]
      zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
      ring
    omega
  have hcomm : (n - 2) * (n - 1) = (n - 1) * (n - 2) := mul_comm _ _
  omega

/-- Corollary 2B strictly beats Szykuła's (2018, Cor. 5) $(n - 1)(n - 2) + 2$ for every $n \ge 5$. -/
theorem avoidingBound_lt_szykula (n : ℕ) (hn : 5 ≤ n) :
    avoidingBound n < (n - 1) * (n - 2) + 2 := by
  rw [← avoidingBound_eq_sum n (by omega)]
  have hmem3 : 3 ∈ Finset.Ico 2 (n - 1) := Finset.mem_Ico.mpr (by omega)
  have hpt : ∀ j ∈ Finset.Ico 2 (n - 1),
      n - Nat.clog 2 j ≤ (n - 1) - (if j = 3 then 1 else 0) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    split_ifs with h3
    · subst h3
      have hcl3 : Nat.clog 2 3 = 2 := by decide
      rw [hcl3]
      omega
    · have hcl1 : 1 ≤ Nat.clog 2 j := by
        exact (Nat.lt_clog_iff_pow_lt (by omega)).mpr (by omega)
      omega
  have hsum_le : ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) ≤
      ∑ j ∈ Finset.Ico 2 (n - 1), ((n - 1) - (if j = 3 then 1 else 0)) :=
    Finset.sum_le_sum hpt
  have hsum_rhs : ∑ j ∈ Finset.Ico 2 (n - 1), ((n - 1) - (if j = 3 then 1 else 0)) + 1 =
      (n - 3) * (n - 1) := by
    have hsplit := Finset.add_sum_erase (Finset.Ico 2 (n - 1))
      (fun j => (n - 1) - (if j = 3 then 1 else 0)) hmem3
    have herase : ∑ j ∈ (Finset.Ico 2 (n - 1)).erase 3, ((n - 1) - (if j = 3 then 1 else 0)) =
        ((n - 3) - 1) * (n - 1) := by
      have hcongr : ∀ j ∈ (Finset.Ico 2 (n - 1)).erase 3,
          (n - 1) - (if j = 3 then 1 else 0) = n - 1 := by
        intro j hj
        have hne : j ≠ 3 := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hmem3,
        Nat.card_Ico, smul_eq_mul]
      have : n - 1 - 2 = n - 3 := by omega
      rw [this]
    rw [← hsplit, herase]
    simp only [↓reduceIte]
    have h1 : (n - 3 - 1) * (n - 1) + (n - 1) = (n - 3) * (n - 1) := by
      have : n - 3 - 1 = n - 4 := by omega
      rw [this]
      zify [show 4 ≤ n by omega, show 3 ≤ n by omega, show 1 ≤ n by omega]
      ring
    omega
  have halg : (n - 1) + (n - 3) * (n - 1) = (n - 1) * (n - 2) := by
    zify [show 3 ≤ n by omega, show 2 ≤ n by omega, show 1 ≤ n by omega]
    ring
  omega

/-- Concrete power-of-two table certifying the sharpened values at $n = 4, 8, 16, 32$. -/
theorem eulerianBoundPow2_values :
    eulerianBound 4 = 7 ∧ eulerianBoundPow2 4 = 6 ∧
    eulerianBound 8 = 39 ∧ eulerianBoundPow2 8 = 38 ∧
    eulerianBound 16 = 191 ∧ eulerianBoundPow2 16 = 190 ∧
    eulerianBound 32 = 863 ∧ eulerianBoundPow2 32 = 862 := by
  decide

end CernyAutomata
