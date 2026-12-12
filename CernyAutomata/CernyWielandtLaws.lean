/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic

/-!
# Exact All-$(n, k)$ Compression, Extension, Avoiding, & Frobenius Laws on $\mathcal{C}_n$ & $\mathcal{W}_n$

Proves unconditionally for all $n$ and every subset size $2 \le k \le n$ ($q = \lfloor n / k \rfloor$):

1. **Exact Extension Laws ($e_{\max} = n$):**
   - `cerny_ext_exact`: for all $n \ge 2$ and $1 \le s < n$, every $s$-subset of $\mathcal{C}_n$
     extends in length $\le n$, while $S^* = \{0, \dots, s - 1\}$ requires length $\ge n$
     (attained by $a b^{n-1}$).
   - `wielandt_ext_exact`: for all $n \ge 3$ and $1 \le s < n$, every $s$-subset of $\mathcal{W}_n$
     extends in length $\le n$, while $S^* = \{0, \dots, s - 1\}$ requires length $\ge n$ via the
     $a^{-1}(T_t) \subseteq T_{t+1}$ invariant.
2. **Exact Wielandt Avoiding Threshold (`wielandt_avoiding_exact`):**
   For all $n \ge 3$ and $s \in \mathrm{Fin}\, n$, $\operatorname{at}(\mathcal{W}_n, s) = s + 1$.
3. **Frobenius Reset Identity on $\mathcal{W}_n$ (`wielandt_exact_rt`):**
   Recovers Ananichev–Gusev–Volkov's exact identity
   $\operatorname{rt}(\mathcal{W}_n) = F(n - 1, n) + 2 = n^2 - 3n + 3$ for all $n \ge 3$ via
   $F(n - 1, n) = n^2 - 3n + 1 \notin \langle n - 1, n \rangle$.
4. **Exact All-$(n, k)$ Compression Laws (`cerny_cmax_exact`, `wielandt_cmax_exact`):**
   - $c_{\max}(\mathcal{C}_n, k) = q(2n + 1 - k(q + 1))$ ($n \ge 2$, $2 \le k \le n$), with
     $c_{\max}(\mathcal{C}_n, 2) = \binom{n}{2}$ (`cmaxCerny_two`).
   - $c_{\max}(\mathcal{W}_n, k) = q(2n - k(q + 1)) + 1 = c_{\max}(\mathcal{C}_n, k) - (q - 1)$
     ($n \ge 3$, $2 \le k \le n$).
5. **Stage-Decoupled Rank-Wall Barrier (`cerny_rank_wall_barrier`):**
   $\sum_{k = 2}^n c_{\max}(\mathcal{C}_n, k) > (n - 1)^2$ for every $n \ge 4$.
-/

@[expose] public section

namespace CernyAutomata

/-! ### Exact Formulas and Basic Identities -/

lemma cmaxCerny_eq_qr (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    cmaxCerny n k = (n / k - 1) * n + (n / k + 1) * (n % k) + n / k := by
  unfold cmaxCerny
  set q := n / k
  set r := n % k
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hrm : r < k := Nat.mod_lt n (by omega)
  have hsub : k * (q + 1) ≤ 2 * n + 1 := by nlinarith
  zify [hq1, hsub]
  have hdivz : (k : ℤ) * q + r = n := by exact_mod_cast hdiv
  nlinarith

lemma cmaxWielandt_eq_qr (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    cmaxWielandt n k = (n / k - 1) * (n - 1) + (n / k + 1) * (n % k) + n / k := by
  unfold cmaxWielandt
  set q := n / k
  set r := n % k
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hrm : r < k := Nat.mod_lt n (by omega)
  have hn1 : 1 ≤ n := by omega
  have hsub : k * (q + 1) ≤ 2 * n := by nlinarith
  zify [hq1, hn1, hsub]
  have hdivz : (k : ℤ) * q + r = n := by exact_mod_cast hdiv
  nlinarith

/-- At $k = 2$, $c_{\max}(\mathcal{C}_n, 2) = \binom{n}{2}$ matches Frankl's ceiling. -/
theorem cmaxCerny_two (n : ℕ) (hn : 2 ≤ n) :
    cmaxCerny n 2 = n * (n - 1) / 2 := by
  rw [cmaxCerny_eq_qr n 2 (by omega) hn]
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h0 | h1
  · have hq : 2 * (n / 2) = n := by omega
    have hq1 : 1 ≤ n / 2 := by omega
    have hpar : n * (n - 1) / 2 = (n / 2) * (n - 1) := by
      nth_rw 1 [← hq]
      rw [mul_assoc]
      exact Nat.mul_div_cancel_left ((n / 2) * (n - 1)) (by decide : 0 < 2)
    rw [h0, hpar]
    zify [hq1, show 1 ≤ n by omega]
    have hqz : 2 * ((n / 2 : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hq
    nlinarith
  · have hq : 2 * (n / 2) + 1 = n := by omega
    have hq1 : 1 ≤ n / 2 := by omega
    have hpar : n * (n - 1) / 2 = n * (n / 2) := by
      have : n - 1 = 2 * (n / 2) := by omega
      rw [this, mul_comm n, mul_assoc, Nat.mul_div_cancel_left _ (by omega), mul_comm]
    rw [h1, hpar]
    zify [hq1, show 1 ≤ n by omega]
    have hqz : 2 * ((n / 2 : ℕ) : ℤ) + 1 = (n : ℤ) := by exact_mod_cast hq
    nlinarith

/-- Exact difference $c_{\max}(\mathcal{C}_n, k) - c_{\max}(\mathcal{W}_n, k) = \lfloor n / k \rfloor - 1$. -/
theorem cmaxCerny_sub_cmaxWielandt (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    cmaxCerny n k = cmaxWielandt n k + (n / k - 1) := by
  rw [cmaxCerny_eq_qr n k (by omega) hkn, cmaxWielandt_eq_qr n k (by omega) hkn]
  have hq1 : 1 ≤ n / k := Nat.div_pos hkn (by omega)
  have hn1 : 1 ≤ n := by omega
  zify [hq1, hn1]
  ring

/-! ### Exact Extension Laws $e_{\max}(\mathcal{C}_n, s) = n$ & $e_{\max}(\mathcal{W}_n, s) = n$ -/

lemma card_prefixSubset (n s : ℕ) (hs : s ≤ n) :
    (prefixSubset n s).card = s := by
  unfold prefixSubset
  conv_rhs => rw [← Finset.card_range s]
  refine Finset.card_bij (fun (x : Fin n) _ => x.val) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
  · intro x₁ _ x₂ _ h
    exact Fin.ext h
  · intro i hi
    have his : i < s := Finset.mem_range.mp hi
    exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩, rfl⟩

/-- Every nonempty proper subset `S ⊆ Fin n` admits a cyclic shift boundary `t ∉ S, (t + 1) % n ∈ S`. -/
private lemma exists_cyclic_boundary {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n))
    (hpos : 1 ≤ S.card) (hlt : S.card < n) :
    ∃ t : ℕ, ∃ ht : t < n,
      (⟨t, ht⟩ : Fin n) ∉ S ∧
      (⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S := by
  by_contra h
  push Not at h
  -- Pick some `x₀ ∉ S` (exists since `S.card < n`)
  have hne_univ : S ≠ Finset.univ := by
    intro hu; rw [hu, Finset.card_univ, Fintype.card_fin] at hlt; omega
  have hex_out : ∃ x : Fin n, x ∉ S := by
    by_contra hall
    push Not at hall
    apply hne_univ
    ext x; simp [hall x]
  obtain ⟨x₀, hx₀⟩ := hex_out
  -- By induction on `d`, `(x₀ + d) % n ∉ S` for all `d`
  have hall_out : ∀ d : ℕ, (⟨(x₀.val + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∉ S := by
    intro d
    induction d with
    | zero =>
      have : (⟨(x₀.val + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = x₀ := by
        apply Fin.ext; simp [Nat.mod_eq_of_lt x₀.isLt]
      rwa [this]
    | succ d ih =>
      have hstep := h ((x₀.val + d) % n) (Nat.mod_lt _ (by omega)) ih
      have heq : ((x₀.val + d) % n + 1) % n = (x₀.val + (d + 1)) % n := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hfin : (⟨((x₀.val + d) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(x₀.val + (d + 1)) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext heq
      rwa [← hfin]
  -- Hence `S = ∅`, contradicting `1 ≤ S.card`
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let d := (n + y.val - x₀.val) % n
  have hyeq : (x₀.val + d) % n = y.val := by
    dsimp only [d]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : x₀.val + (n + y.val - x₀.val) = n + y.val := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt y.isLt]
  have hy_out := hall_out d
  have : (⟨(x₀.val + d) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = y := Fin.ext hyeq
  rw [this] at hy_out
  exact hy_out hy

/-- In $\mathcal{C}_n$, if `1 ∈ T` and `0 ∉ T`, then `|a⁻¹(T)| = |T| + 1 > |T|`. -/
lemma cerny_preimg_a_extends (n : ℕ) (hn : 2 ≤ n) (T : Finset (Fin n))
    (h1 : (⟨1, by omega⟩ : Fin n) ∈ T) (h0 : (⟨0, by omega⟩ : Fin n) ∉ T) :
    T.card < (preimgSet (CernyDFA n hn) [false] T).card := by
  have heq : preimgSet (CernyDFA n hn) [false] T = insert ⟨0, by omega⟩ T := by
    ext x
    simp only [mem_preimgSet, evalWord_singleton, CernyDFA, Finset.mem_insert]
    by_cases hx0 : x.val = 0
    · have hx : x = ⟨0, by omega⟩ := Fin.ext hx0
      simp [hx, h1]
    · have hxne : x ≠ ⟨0, by omega⟩ := fun h => hx0 (congrArg Fin.val h)
      simp [hx0, hxne]
  rw [heq, Finset.card_insert_of_notMem h0]
  omega

/-- In $\mathcal{W}_n$, if `1 ∈ T` and `0 ∉ T`, then `|a⁻¹(T)| = |T| + 1 > |T|`. -/
lemma wielandt_preimg_a_extends (n : ℕ) (hn : 3 ≤ n) (T : Finset (Fin n))
    (h1 : (⟨1, by omega⟩ : Fin n) ∈ T) (h0 : (⟨0, by omega⟩ : Fin n) ∉ T) :
    T.card < (preimgSet (WielandtDFA n hn) [false] T).card := by
  -- Compare with `b⁻¹(T)`, which has size `|T|` (`b` is bijective):
  -- `a⁻¹(T) = insert (n - 1) (b⁻¹(T))`, and `(n - 1) ∉ b⁻¹(T)` since `b(n - 1) = 0 ∉ T`!
  have hbij : Function.Bijective (fun q : Fin n => evalWord (WielandtDFA n hn) q [true]) := by
    have hinv : Function.LeftInverse
        (fun q : Fin n => (⟨(q.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
        (fun q : Fin n => evalWord (WielandtDFA n hn) q [true]) := by
      intro q
      apply Fin.ext
      simp only [evalWord_singleton, WielandtDFA]
      rw [Nat.mod_add_mod]
      have : q.val + 1 + (n - 1) = n + q.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt q.isLt]
    have hrinv : Function.RightInverse
        (fun q : Fin n => (⟨(q.val + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
        (fun q : Fin n => evalWord (WielandtDFA n hn) q [true]) := by
      intro q
      apply Fin.ext
      simp only [evalWord_singleton, WielandtDFA]
      rw [Nat.mod_add_mod]
      have : q.val + (n - 1) + 1 = n + q.val := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt q.isLt]
    exact ⟨hinv.injective, hrinv.surjective⟩
  have hcard_b : (preimgSet (WielandtDFA n hn) [true] T).card = T.card :=
    card_preimgSet_eq_card_of_bijective (WielandtDFA n hn) [true] T hbij
  have hlast_not : (⟨n - 1, by omega⟩ : Fin n) ∉ preimgSet (WielandtDFA n hn) [true] T := by
    rw [mem_preimgSet]
    simp only [evalWord_singleton, WielandtDFA]
    have hmod : (n - 1 + 1) % n = 0 := by
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have hfin : (⟨(n - 1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
      Fin.ext hmod
    rwa [hfin]
  have heq : preimgSet (WielandtDFA n hn) [false] T =
      insert ⟨n - 1, by omega⟩ (preimgSet (WielandtDFA n hn) [true] T) := by
    ext x
    simp only [mem_preimgSet, evalWord_singleton, WielandtDFA, Finset.mem_insert]
    by_cases hlt : x.val + 1 < n
    · have hne : x ≠ ⟨n - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
      have hmod : (x.val + 1) % n = x.val + 1 := Nat.mod_eq_of_lt hlt
      have hfin : (⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨x.val + 1, hlt⟩ :=
        Fin.ext hmod
      simp only [hlt, ↓reduceDIte, hne, false_or, hfin]
    · have hx : x = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [hx, hnot, h1]
  rw [heq, Finset.card_insert_of_notMem hlast_not, hcard_b]
  omega

private lemma cerny_b_pow_bijective (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    Function.Bijective (fun q : Fin n => evalWord (CernyDFA n hn) q (List.replicate t true)) := by
  let inv : Fin n → Fin n := fun q => ⟨(q.val + (n - t % n)) % n, Nat.mod_lt _ (by omega)⟩
  have hL : Function.LeftInverse inv (fun q => evalWord (CernyDFA n hn) q (List.replicate t true)) := by
    intro q
    apply Fin.ext
    dsimp only [inv]
    rw [cerny_eval_b_pow, Nat.mod_add_mod]
    have hdiv : n * (t / n) + t % n = t := Nat.div_add_mod t n
    have h1 : q.val + t + (n - t % n) = q.val + n * (t / n + 1) := by
      have : t % n < n := Nat.mod_lt t (by omega)
      have : n * (t / n + 1) = n * (t / n) + n := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  have hR : Function.RightInverse inv (fun q => evalWord (CernyDFA n hn) q (List.replicate t true)) := by
    intro q
    apply Fin.ext
    dsimp only [inv]
    rw [cerny_eval_b_pow, Nat.mod_add_mod]
    have hdiv : n * (t / n) + t % n = t := Nat.div_add_mod t n
    have h1 : q.val + (n - t % n) + t = q.val + n * (t / n + 1) := by
      have : t % n < n := Nat.mod_lt t (by omega)
      have : n * (t / n + 1) = n * (t / n) + n := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  exact ⟨hL.injective, hR.surjective⟩

private lemma wielandt_b_pow_bijective (n : ℕ) (hn : 3 ≤ n) (t : ℕ) :
    Function.Bijective (fun q : Fin n => evalWord (WielandtDFA n hn) q (List.replicate t true)) := by
  let inv : Fin n → Fin n := fun q => ⟨(q.val + (n - t % n)) % n, Nat.mod_lt _ (by omega)⟩
  have hL : Function.LeftInverse inv (fun q => evalWord (WielandtDFA n hn) q (List.replicate t true)) := by
    intro q
    apply Fin.ext
    dsimp only [inv]
    rw [wielandt_eval_b_pow, Nat.mod_add_mod]
    have hdiv : n * (t / n) + t % n = t := Nat.div_add_mod t n
    have h1 : q.val + t + (n - t % n) = q.val + n * (t / n + 1) := by
      have : t % n < n := Nat.mod_lt t (by omega)
      have : n * (t / n + 1) = n * (t / n) + n := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  have hR : Function.RightInverse inv (fun q => evalWord (WielandtDFA n hn) q (List.replicate t true)) := by
    intro q
    apply Fin.ext
    dsimp only [inv]
    rw [wielandt_eval_b_pow, Nat.mod_add_mod]
    have hdiv : n * (t / n) + t % n = t := Nat.div_add_mod t n
    have h1 : q.val + (n - t % n) + t = q.val + n * (t / n + 1) := by
      have : t % n < n := Nat.mod_lt t (by omega)
      have : n * (t / n + 1) = n * (t / n) + n := by ring
      omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.isLt]
  exact ⟨hL.injective, hR.surjective⟩

/-- **Exact Černý Extension Law:**
    For every $n \ge 2$ and $1 \le s < n$, every $s$-subset of $\mathcal{C}_n$ admits an extending
    word of length $\le n$, and $S^* = \{0, \dots, s - 1\}$ achieves exact minimum extension length $n$. -/
theorem cerny_ext_exact (n : ℕ) (hn : 2 ≤ n) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    (∀ S : Finset (Fin n), S.card = s →
      ∃ w : List Bool, w.length ≤ n ∧ IsExtWord (CernyDFA n hn) S w) ∧
    (∃ w : List Bool, w.length = n ∧ IsExtWord (CernyDFA n hn) (prefixSubset n s) w) ∧
    (∀ w : List Bool, IsExtWord (CernyDFA n hn) (prefixSubset n s) w → n ≤ w.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hScard
    obtain ⟨t, ht, htnot, htin⟩ := exists_cyclic_boundary (by omega) S (by omega) (by omega)
    refine ⟨false :: List.replicate t true, by simp; omega, ?_⟩
    unfold IsExtWord
    rw [preimgSet_cons]
    set T := preimgSet (CernyDFA n hn) (List.replicate t true) S
    have hTcard : T.card = S.card :=
      card_preimgSet_eq_card_of_bijective (CernyDFA n hn) (List.replicate t true) S
        (cerny_b_pow_bijective n hn t)
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ T := by
      rw [mem_preimgSet]
      have hv := cerny_eval_b_pow n hn ⟨1, by omega⟩ t
      have : evalWord (CernyDFA n hn) ⟨1, by omega⟩ (List.replicate t true) =
          ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; rw [hv]; dsimp; rw [add_comm]
      rw [this]; exact htin
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ T := by
      rw [mem_preimgSet]
      have hv := cerny_eval_b_pow n hn ⟨0, by omega⟩ t
      have : evalWord (CernyDFA n hn) ⟨0, by omega⟩ (List.replicate t true) = ⟨t, ht⟩ := by
        apply Fin.ext; rw [hv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt ht]
      rw [this]; exact htnot
    rw [← hTcard]
    exact cerny_preimg_a_extends n hn T h1 h0
  · refine ⟨false :: List.replicate (n - 1) true, by simp; omega, ?_⟩
    unfold IsExtWord
    rw [preimgSet_cons]
    set T := preimgSet (CernyDFA n hn) (List.replicate (n - 1) true) (prefixSubset n s)
    have hTcard : T.card = (prefixSubset n s).card :=
      card_preimgSet_eq_card_of_bijective (CernyDFA n hn) (List.replicate (n - 1) true)
        (prefixSubset n s) (cerny_b_pow_bijective n hn (n - 1))
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ T := by
      rw [mem_preimgSet]
      have hv := cerny_eval_b_pow n hn ⟨1, by omega⟩ (n - 1)
      have : (evalWord (CernyDFA n hn) ⟨1, by omega⟩ (List.replicate (n - 1) true)).val = 0 := by
        rw [hv]; dsimp; rw [show 1 + (n - 1) = n by omega, Nat.mod_self]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ T := by
      rw [mem_preimgSet]
      have hv := cerny_eval_b_pow n hn ⟨0, by omega⟩ (n - 1)
      have : (evalWord (CernyDFA n hn) ⟨0, by omega⟩ (List.replicate (n - 1) true)).val = n - 1 := by
        rw [hv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      intro hm
      have hlt := (Finset.mem_filter.mp hm).2
      omega
    rw [← hTcard]
    exact cerny_preimg_a_extends n hn T h1 h0
  · intro w hw
    by_contra hlt
    have hlen : w.length ≤ n - 1 := by omega
    let T : ℕ → Finset (Fin n) := fun t =>
      preimgSet (CernyDFA n hn) (List.replicate t true) (prefixSubset n s)
    have hinv : ∀ (u : List Bool) (t : ℕ), t + u.length ≤ n - 1 →
        ∀ U : Finset (Fin n), U ⊆ T t → ∃ t' ≤ t + u.length, preimgSet (CernyDFA n hn) u U ⊆ T t' := by
      intro u
      refine List.reverseRecOn u ?_ ?_
      · intro t _ U hU
        exact ⟨t, by simp, by simpa using hU⟩
      · intro v c ih t ht U hU
        simp only [List.length_append, List.length_singleton] at ht
        rw [preimgSet_append]
        cases c with
        | false =>
          -- Since `t ≤ n - 2`, `1 ∈ T t → 0 ∈ T t`, so `a⁻¹(U) ⊆ T t`!
          have hstep : preimgSet (CernyDFA n hn) [false] U ⊆ T t := by
            intro x hx
            rw [mem_preimgSet, evalWord_singleton] at hx
            have hxT : (CernyDFA n hn).δ x false ∈ T t := hU hx
            rw [mem_preimgSet] at hxT ⊢
            by_cases hx0 : x.val = 0
            · have h1val : (evalWord (CernyDFA n hn) ⟨1, by omega⟩ (List.replicate t true)).val = 1 + t := by
                rw [cerny_eval_b_pow]; dsimp; exact Nat.mod_eq_of_lt (by omega)
              have h1mem : (evalWord (CernyDFA n hn) ⟨1, by omega⟩ (List.replicate t true)) ∈ prefixSubset n s := by
                simpa [CernyDFA, hx0] using hxT
              have h1lt : 1 + t < s := by
                have := (Finset.mem_filter.mp h1mem).2
                omega
              have h0val : (evalWord (CernyDFA n hn) x (List.replicate t true)).val = t := by
                rw [cerny_eval_b_pow, hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
            · simpa [CernyDFA, hx0] using hxT
          obtain ⟨t', ht'le, hsub⟩ := ih t (by omega) _ hstep
          exact ⟨t', by simp; omega, hsub⟩
        | true =>
          have hstep : preimgSet (CernyDFA n hn) [true] U ⊆ T (t + 1) := by
            have hTsucc : T (t + 1) = preimgSet (CernyDFA n hn) [true] (T t) := by
              dsimp only [T]
              rw [List.replicate_succ, preimgSet_cons]
            rw [hTsucc]
            exact preimgSet_mono (CernyDFA n hn) [true] hU
          obtain ⟨t', ht'le, hsub⟩ := ih (t + 1) (by omega) _ hstep
          exact ⟨t', by simp; omega, hsub⟩
    obtain ⟨t', _, hsub⟩ := hinv w 0 (by omega) (prefixSubset n s) (by simp [T])
    have hcard_le : (preimgSet (CernyDFA n hn) w (prefixSubset n s)).card ≤ (T t').card :=
      Finset.card_le_card hsub
    have hTcard : (T t').card = (prefixSubset n s).card :=
      card_preimgSet_eq_card_of_bijective (CernyDFA n hn) (List.replicate t' true)
        (prefixSubset n s) (cerny_b_pow_bijective n hn t')
    unfold IsExtWord at hw
    omega

/-- **Exact Wielandt Extension Law:**
    For every $n \ge 3$ and $1 \le s < n$, every $s$-subset of $\mathcal{W}_n$ admits an extending
    word of length $\le n$, and $S^* = \{0, \dots, s - 1\}$ achieves exact minimum extension length $n$
    via the $a^{-1}(T_t) \subseteq T_{t+1}$ invariant. -/
theorem wielandt_ext_exact (n : ℕ) (hn : 3 ≤ n) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    (∀ S : Finset (Fin n), S.card = s →
      ∃ w : List Bool, w.length ≤ n ∧ IsExtWord (WielandtDFA n hn) S w) ∧
    (∃ w : List Bool, w.length = n ∧ IsExtWord (WielandtDFA n hn) (prefixSubset n s) w) ∧
    (∀ w : List Bool, IsExtWord (WielandtDFA n hn) (prefixSubset n s) w → n ≤ w.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S hScard
    obtain ⟨t, ht, htnot, htin⟩ := exists_cyclic_boundary (by omega) S (by omega) (by omega)
    refine ⟨false :: List.replicate t true, by simp; omega, ?_⟩
    unfold IsExtWord
    rw [preimgSet_cons]
    set T := preimgSet (WielandtDFA n hn) (List.replicate t true) S
    have hTcard : T.card = S.card :=
      card_preimgSet_eq_card_of_bijective (WielandtDFA n hn) (List.replicate t true) S
        (wielandt_b_pow_bijective n hn t)
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ T := by
      rw [mem_preimgSet]
      have hv := wielandt_eval_b_pow n hn ⟨1, by omega⟩ t
      have : evalWord (WielandtDFA n hn) ⟨1, by omega⟩ (List.replicate t true) =
          ⟨(t + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; rw [hv]; dsimp; rw [add_comm]
      rw [this]; exact htin
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ T := by
      rw [mem_preimgSet]
      have hv := wielandt_eval_b_pow n hn ⟨0, by omega⟩ t
      have : evalWord (WielandtDFA n hn) ⟨0, by omega⟩ (List.replicate t true) = ⟨t, ht⟩ := by
        apply Fin.ext; rw [hv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt ht]
      rw [this]; exact htnot
    rw [← hTcard]
    exact wielandt_preimg_a_extends n hn T h1 h0
  · refine ⟨false :: List.replicate (n - 1) true, by simp; omega, ?_⟩
    unfold IsExtWord
    rw [preimgSet_cons]
    set T := preimgSet (WielandtDFA n hn) (List.replicate (n - 1) true) (prefixSubset n s)
    have hTcard : T.card = (prefixSubset n s).card :=
      card_preimgSet_eq_card_of_bijective (WielandtDFA n hn) (List.replicate (n - 1) true)
        (prefixSubset n s) (wielandt_b_pow_bijective n hn (n - 1))
    have h1 : (⟨1, by omega⟩ : Fin n) ∈ T := by
      rw [mem_preimgSet]
      have hv := wielandt_eval_b_pow n hn ⟨1, by omega⟩ (n - 1)
      have : (evalWord (WielandtDFA n hn) ⟨1, by omega⟩ (List.replicate (n - 1) true)).val = 0 := by
        rw [hv]; dsimp; rw [show 1 + (n - 1) = n by omega, Nat.mod_self]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have h0 : (⟨0, by omega⟩ : Fin n) ∉ T := by
      rw [mem_preimgSet]
      have hv := wielandt_eval_b_pow n hn ⟨0, by omega⟩ (n - 1)
      have : (evalWord (WielandtDFA n hn) ⟨0, by omega⟩ (List.replicate (n - 1) true)).val = n - 1 := by
        rw [hv]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      intro hm
      have hlt := (Finset.mem_filter.mp hm).2
      omega
    rw [← hTcard]
    exact wielandt_preimg_a_extends n hn T h1 h0
  · intro w hw
    by_contra hlt
    have hlen : w.length ≤ n - 1 := by omega
    let T : ℕ → Finset (Fin n) := fun t =>
      preimgSet (WielandtDFA n hn) (List.replicate t true) (prefixSubset n s)
    have hinv : ∀ (u : List Bool) (t : ℕ), t + u.length ≤ n - 1 →
        ∀ U : Finset (Fin n), U ⊆ T t → preimgSet (WielandtDFA n hn) u U ⊆ T (t + u.length) := by
      intro u
      refine List.reverseRecOn u ?_ ?_
      · intro t _ U hU
        simpa using hU
      · intro v c ih t ht U hU
        simp only [List.length_append, List.length_singleton] at ht ⊢
        rw [preimgSet_append]
        have hstep : preimgSet (WielandtDFA n hn) [c] U ⊆ T (t + 1) := by
          cases c with
          | true =>
            have hTsucc : T (t + 1) = preimgSet (WielandtDFA n hn) [true] (T t) := by
              dsimp only [T]
              rw [List.replicate_succ, preimgSet_cons]
            rw [hTsucc]
            exact preimgSet_mono (WielandtDFA n hn) [true] hU
          | false =>
            -- Key invariant: `a⁻¹(T_t) ⊆ T_{t + 1}` for all `t ≤ n - 2`!
            intro x hx
            rw [mem_preimgSet, evalWord_singleton] at hx
            have hxT : (WielandtDFA n hn).δ x false ∈ T t := hU hx
            have hTsucc : T (t + 1) = preimgSet (WielandtDFA n hn) [true] (T t) := by
              dsimp only [T]
              rw [List.replicate_succ, preimgSet_cons]
            rw [hTsucc, mem_preimgSet, evalWord_singleton]
            by_cases hxlt : x.val + 1 < n
            · have heq : (WielandtDFA n hn).δ x true = (WielandtDFA n hn).δ x false := by
                apply Fin.ext
                simp [WielandtDFA, hxlt, Nat.mod_eq_of_lt hxlt]
              rwa [heq]
            · -- `x = n - 1`: `a(x) = 1 ∈ T t`, and `1 ∈ T t → 0 ∈ T t` since `t ≤ n - 2`!
              have ha1 : (WielandtDFA n hn).δ x false = ⟨1, by omega⟩ := by
                simp [WielandtDFA, hxlt]
              have hb0 : (WielandtDFA n hn).δ x true = ⟨0, by omega⟩ := by
                apply Fin.ext
                simp only [WielandtDFA]
                have hxval : x.val = n - 1 := by omega
                rw [hxval, show n - 1 + 1 = n by omega, Nat.mod_self]
              rw [ha1] at hxT
              rw [hb0, mem_preimgSet]
              rw [mem_preimgSet] at hxT
              have h1val : (evalWord (WielandtDFA n hn) ⟨1, by omega⟩ (List.replicate t true)).val = 1 + t := by
                rw [wielandt_eval_b_pow]; dsimp; exact Nat.mod_eq_of_lt (by omega)
              have h1lt : 1 + t < s := by
                have := (Finset.mem_filter.mp hxT).2
                omega
              have h0val : (evalWord (WielandtDFA n hn) ⟨0, by omega⟩ (List.replicate t true)).val = t := by
                rw [wielandt_eval_b_pow]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hres := ih (t + 1) (by omega) _ hstep
        rw [show t + (v.length + 1) = t + 1 + v.length by omega]
        exact hres
    have hsub := hinv w 0 (by omega) (prefixSubset n s) (by simp [T])
    have hcard_le : (preimgSet (WielandtDFA n hn) w (prefixSubset n s)).card ≤ (T (0 + w.length)).card :=
      Finset.card_le_card hsub
    have hTcard : (T (0 + w.length)).card = (prefixSubset n s).card :=
      card_preimgSet_eq_card_of_bijective (WielandtDFA n hn) (List.replicate (0 + w.length) true)
        (prefixSubset n s) (wielandt_b_pow_bijective n hn (0 + w.length))
    unfold IsExtWord at hw
    omega

/-! ### Exact Wielandt Avoiding Threshold & Frobenius Reset Identity -/

/-- On states `{0, ..., n - 2}`, both letters of $\mathcal{W}_n$ act identically as `i ↦ i + 1`. -/
lemma wielandt_linear_run (n : ℕ) (hn : 3 ≤ n) (w : List Bool) (x : Fin n)
    (hx : x.val + w.length < n) :
    (evalWord (WielandtDFA n hn) x w).val = x.val + w.length := by
  induction w generalizing x with
  | nil => simp
  | cons c t ih =>
    simp only [List.length_cons] at hx ⊢
    rw [evalWord_cons]
    have hstep : ((WielandtDFA n hn).δ x c).val = x.val + 1 := by
      cases c <;> simp [WielandtDFA, show x.val + 1 < n by omega,
        Nat.mod_eq_of_lt (show x.val + 1 < n by omega)]
    have hih := ih ((WielandtDFA n hn).δ x c) (by omega)
    omega

/-- **Exact Avoiding Threshold on $\mathcal{W}_n$:**
    For every $n \ge 3$ and every state $s \in \mathrm{Fin}\, n$,
    $\operatorname{at}(\mathcal{W}_n, s) = s + 1$. -/
theorem wielandt_avoiding_exact (n : ℕ) (hn : 3 ≤ n) (s : Fin n) :
    HasExactAvoidingThreshold (WielandtDFA n hn) s (s.val + 1) := by
  constructor
  · refine ⟨false :: List.replicate s.val true, by simp, ?_⟩
    unfold IsAvoidWord
    rw [mem_imgSet]
    rintro ⟨q, _, hq⟩
    rw [evalWord_cons] at hq
    have hv := wielandt_eval_b_pow n hn ((WielandtDFA n hn).δ q false) s.val
    rw [hq] at hv
    have ha_pos : 1 ≤ ((WielandtDFA n hn).δ q false).val := by
      simp only [WielandtDFA]
      split_ifs <;> simp
    have ha_lt : ((WielandtDFA n hn).δ q false).val < n := ((WielandtDFA n hn).δ q false).isLt
    have hs_lt : s.val < n := s.isLt
    by_cases hsum : ((WielandtDFA n hn).δ q false).val + s.val < n
    · rw [Nat.mod_eq_of_lt hsum] at hv
      omega
    · have hsub : ((WielandtDFA n hn).δ q false).val + s.val =
          n + (((WielandtDFA n hn).δ q false).val + s.val - n) := by omega
      have hrem : ((WielandtDFA n hn).δ q false).val + s.val - n < n := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt hrem] at hv
      omega
  · intro w hw
    by_contra hlt
    have hle : w.length ≤ s.val := by omega
    let x : Fin n := ⟨s.val - w.length, by omega⟩
    have hrun := wielandt_linear_run n hn w x (by dsimp [x]; omega)
    have hEq : evalWord (WielandtDFA n hn) x w = s := by
      apply Fin.ext; rw [hrun]; dsimp [x]; omega
    exact hw (mem_imgSet.mpr ⟨x, Finset.mem_univ x, hEq⟩)

/-- Sylvester–Frobenius non-membership: $F(n - 1, n) = n^2 - 3n + 1 \notin \langle n - 1, n \rangle$. -/
theorem frobeniusNotInSemigroup (n : ℕ) (hn : 3 ≤ n) :
    ∀ u v : ℕ, u * (n - 1) + v * n ≠ n ^ 2 - 3 * n + 1 := by
  intro u v h
  have hle : 3 * n ≤ n ^ 2 := by nlinarith
  have hmod : (u * (n - 1) + v * n) % n = (n ^ 2 - 3 * n + 1) % n := congrArg (· % n) h
  have h1 : (n ^ 2 - 3 * n + 1) % n = 1 := by
    have : n ^ 2 - 3 * n + 1 = (n - 3) * n + 1 := by
      zify [show 3 ≤ n by omega, hle]; ring
    rw [this, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have h2 : (u * (n - 1) + v * n) % n = (u * (n - 1)) % n := by
    rw [Nat.add_mul_mod_self_right]
  rw [h1, h2] at hmod
  -- Since `u * (n - 1) ≡ 1 (mod n)`, we have `(u + 1) ≡ 0 (mod n)`, so `n - 1 ≤ u`!
  have hu_ge : n - 1 ≤ u := by
    by_contra hult
    have hu_lt : u < n - 1 := by omega
    by_cases hu0 : u = 0
    · subst hu0; simp at hmod
    · have hprod : u * (n - 1) = (u - 1) * n + (n - u) := by
        zify [show 1 ≤ n by omega, show 1 ≤ u by omega, show u ≤ n by omega]; ring
      rw [hprod, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  have hbig : (n - 1) * (n - 1) ≤ u * (n - 1) + v * n := by
    have := Nat.mul_le_mul_right (n - 1) hu_ge
    omega
  have hstrict : n ^ 2 - 3 * n + 1 < (n - 1) * (n - 1) := by
    zify [show 1 ≤ n by omega, hle]
    nlinarith
  omega

/-- Every directed $1 \to 1$ walk in $\mathcal{W}_n$ has length in $\langle n - 1, n \rangle$. -/
lemma wielandt_walk_one_to_one (n : ℕ) (hn : 3 ≤ n) :
    ∀ k : ℕ, ∀ w : List Bool, w.length = k →
      evalWord (WielandtDFA n hn) ⟨1, by omega⟩ w = ⟨1, by omega⟩ →
      ∃ u v : ℕ, w.length = u * (n - 1) + v * n := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hlen hwalk
    by_cases hk0 : k = 0
    · exact ⟨0, 0, by omega⟩
    · -- Must have `k ≥ n - 1`, else `wielandt_linear_run` lands at `1 + k ≠ 1`
      have hge : n - 1 ≤ k := by
        by_contra hlt
        have hrun := wielandt_linear_run n hn w ⟨1, by omega⟩ (by dsimp; omega)
        rw [hwalk, hlen] at hrun
        simp at hrun
        omega
      -- Split off the first `n - 2` steps: lands at `n - 1`
      let w₁ := w.take (n - 2)
      let w₂ := w.drop (n - 2)
      have hw_split : w = w₁ ++ w₂ := (List.take_append_drop (n - 2) w).symm
      have hw₁_len : w₁.length = n - 2 := by
        dsimp only [w₁]; rw [List.length_take]; omega
      have hmid : evalWord (WielandtDFA n hn) ⟨1, by omega⟩ w₁ = ⟨n - 1, by omega⟩ := by
        apply Fin.ext
        rw [wielandt_linear_run n hn w₁ ⟨1, by omega⟩ (by dsimp; omega), hw₁_len]
        dsimp; omega
      rw [hw_split, evalWord_append, hmid] at hwalk
      have hw₂_len : w₂.length = k - (n - 2) := by
        dsimp only [w₂]; rw [List.length_drop, hlen]
      cases hw₂_eq : w₂ with
      | nil =>
        rw [hw₂_eq] at hw₂_len; simp at hw₂_len; omega
      | cons c rest =>
        rw [hw₂_eq, evalWord_cons] at hwalk
        rw [hw₂_eq, List.length_cons] at hw₂_len
        cases c with
        | false =>
          -- `(n - 1) --a--> 1`, so `rest` is a `1 → 1` walk of length `k - (n - 1)`!
          have ha : (WielandtDFA n hn).δ ⟨n - 1, by omega⟩ false = ⟨1, by omega⟩ := by
            have hnot : ¬ (n - 1 + 1 < n) := by omega
            simp [WielandtDFA, hnot]
          rw [ha] at hwalk
          obtain ⟨u, v, huv⟩ := ih rest.length (by omega) rest rfl hwalk
          refine ⟨u + 1, v, ?_⟩
          have : (u + 1) * (n - 1) = u * (n - 1) + (n - 1) := by ring
          omega
        | true =>
          -- `(n - 1) --b--> 0`, so `rest` must be nonempty and its first step maps `0 ↦ 1`!
          have hb : (WielandtDFA n hn).δ ⟨n - 1, by omega⟩ true = ⟨0, by omega⟩ := by
            apply Fin.ext
            simp only [WielandtDFA]
            rw [show n - 1 + 1 = n by omega, Nat.mod_self]
          rw [hb] at hwalk
          cases hrest_eq : rest with
          | nil =>
            rw [hrest_eq, evalWord_nil] at hwalk
            have := congrArg Fin.val hwalk
            simp at this
          | cons d tail =>
            rw [hrest_eq, evalWord_cons] at hwalk
            rw [hrest_eq, List.length_cons] at hw₂_len
            have hd : (WielandtDFA n hn).δ ⟨0, by omega⟩ d = ⟨1, by omega⟩ := by
              cases d <;> apply Fin.ext <;> simp [WielandtDFA, show 1 < n by omega,
                Nat.mod_eq_of_lt (show 1 < n by omega)]
            rw [hd] at hwalk
            obtain ⟨u, v, huv⟩ := ih tail.length (by omega) tail rfl hwalk
            refine ⟨u, v + 1, ?_⟩
            have : (v + 1) * n = v * n + n := by ring
            omega

/-- **Exact Frobenius Reset Identity on $\mathcal{W}_n$ (Ananichev–Gusev–Volkov):**
    For every $n \ge 3$, $\operatorname{rt}(\mathcal{W}_n) = F(n - 1, n) + 2 = n^2 - 3n + 3$. -/
theorem wielandt_exact_rt (n : ℕ) (hn : 3 ≤ n) :
    HasExactResetThreshold (WielandtDFA n hn) (n ^ 2 - 3 * n + 3) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  constructor
  · exact ⟨wielandtSyncWord n, wielandtSyncWord_length n hn, wielandtSyncWord_isSyncWord n hn⟩
  · intro w hw
    by_contra hlt
    have hex : ∃ ℓ : ℕ, ∃ u : List Bool, u.length = ℓ ∧ IsSyncWord (WielandtDFA n hn) u :=
      ⟨w.length, w, rfl, hw⟩
    classical
    let ℓ₀ := Nat.find hex
    obtain ⟨w₀, hw₀_len, hw₀_sync⟩ := Nat.find_spec hex
    have hmin : ∀ ℓ' < ℓ₀, ¬ ∃ u : List Bool, u.length = ℓ' ∧ IsSyncWord (WielandtDFA n hn) u :=
      fun ℓ' hlt' => Nat.find_min hex hlt'
    have hℓ₀_le : ℓ₀ ≤ n ^ 2 - 3 * n + 2 := by
      have : ℓ₀ ≤ w.length := Nat.find_min' hex ⟨w, rfl, hw⟩
      omega
    -- `w₀` is nonempty since `n ≥ 3`
    have hw₀_ne : w₀ ≠ [] := by
      intro hnil
      subst hnil
      unfold IsSyncWord at hw₀_sync
      simp at hw₀_sync
      omega
    -- Write `w₀ = u ++ [c]`
    let u := w₀.dropLast
    let c := w₀.getLast hw₀_ne
    have hw₀_eq : w₀ = u ++ [c] := (List.dropLast_append_getLast hw₀_ne).symm
    have hu_len : u.length = ℓ₀ - 1 := by
      dsimp only [u]; rw [List.length_dropLast, hw₀_len]
    have hℓ₀_pos : 1 ≤ ℓ₀ := by
      have : 0 < w₀.length := List.length_pos_of_ne_nil hw₀_ne
      omega
    -- `c` cannot be `true` (`b` is bijective, so `u` would already be synchronizing!)
    have hc_false : c = false := by
      cases hc : c with
      | false => rfl
      | true =>
        exfalso
        have husync : IsSyncWord (WielandtDFA n hn) u := by
          unfold IsSyncWord at hw₀_sync ⊢
          rw [hw₀_eq, hc, imgSet_append] at hw₀_sync
          have hinj : Function.Injective (fun q : Fin n => evalWord (WielandtDFA n hn) q [true]) :=
            (wielandt_b_pow_bijective n hn 1).1
          have hcard : (imgSet (WielandtDFA n hn) [true] (imgSet (WielandtDFA n hn) u Finset.univ)).card =
              (imgSet (WielandtDFA n hn) u Finset.univ).card :=
            Finset.card_image_of_injective _ hinj
          omega
        exact hmin u.length (by omega) ⟨u, rfl, husync⟩
    -- The unique sync target `t` of `w₀` must be `1`
    have hw₀_tgt : ∀ q : Fin n, evalWord (WielandtDFA n hn) q w₀ = ⟨1, by omega⟩ := by
      rw [isSyncWord_iff_exists_unique_target] at hw₀_sync
      obtain ⟨t, ht⟩ := hw₀_sync
      have ht_eq : t = ⟨1, by omega⟩ := by
        have ht_ne0 : t.val ≠ 0 := by
          have h0 := ht ⟨0, by omega⟩
          rw [hw₀_eq, hc_false, evalWord_append, evalWord_singleton] at h0
          have : 1 ≤ ((WielandtDFA n hn).δ (evalWord (WielandtDFA n hn) ⟨0, by omega⟩ u) false).val := by
            simp only [WielandtDFA]; split_ifs <;> simp
          omega
        by_contra htne1
        have ht2 : 2 ≤ t.val := by
          have : t.val ≠ 1 := fun h => htne1 (Fin.ext h)
          omega
        -- Then every `evalWord q u` must equal `t - 1`, so `u` synchronizes!
        have husync : IsSyncWord (WielandtDFA n hn) u := by
          rw [isSyncWord_iff_exists_unique_target]
          refine ⟨⟨t.val - 1, by omega⟩, fun q => ?_⟩
          have hq := ht q
          rw [hw₀_eq, hc_false, evalWord_append, evalWord_singleton] at hq
          set p := evalWord (WielandtDFA n hn) q u
          apply Fin.ext
          dsimp
          simp only [WielandtDFA] at hq
          split_ifs at hq with hp
          · have := congrArg Fin.val hq; dsimp at this; omega
          · have := congrArg Fin.val hq; dsimp at this; omega
        exact hmin u.length (by omega) ⟨u, rfl, husync⟩
      subst ht_eq
      exact ht
    -- Pad `w₀` on the left with `b^pad` to exact length `n^2 - 3n + 2`
    let pad := (n ^ 2 - 3 * n + 2) - ℓ₀
    let w' := List.replicate pad true ++ w₀
    have hw'_len : w'.length = n ^ 2 - 3 * n + 2 := by
      simp [w', pad, hw₀_len]; omega
    have hw'_eval : evalWord (WielandtDFA n hn) ⟨0, by omega⟩ w' = ⟨1, by omega⟩ := by
      simp only [w', evalWord_append]
      exact hw₀_tgt _
    cases hw'_eq : w' with
    | nil =>
      rw [hw'_eq] at hw'_len; simp at hw'_len
    | cons d tail =>
      rw [hw'_eq, evalWord_cons] at hw'_eval
      rw [hw'_eq, List.length_cons] at hw'_len
      have hd : (WielandtDFA n hn).δ ⟨0, by omega⟩ d = ⟨1, by omega⟩ := by
        cases d <;> apply Fin.ext <;> simp [WielandtDFA, show 1 < n by omega,
          Nat.mod_eq_of_lt (show 1 < n by omega)]
      rw [hd] at hw'_eval
      obtain ⟨u_c, v_c, huv⟩ := wielandt_walk_one_to_one n hn tail.length tail rfl hw'_eval
      have htail_len : tail.length = n ^ 2 - 3 * n + 1 := by omega
      exact frobeniusNotInSemigroup n hn u_c v_c (huv.symm.trans htail_len)

/-! ### Unified Adjacent-Arc Compression Potential & Optimal Witness Subset -/

/-- Oriented pair-merge cost for `0 ≤ u₁ < u₂ < n` with cycle step length `M`
    (`M = n` for $\mathcal{C}_n$, `M = n - 1` for $\mathcal{W}_n$). -/
def pairDist (n M u₁ u₂ : ℕ) : ℕ :=
  min (u₂ + (u₂ - u₁ - 1) * M + 1) (u₁ + (n + u₁ - u₂ - 1) * M + 1)

/-- Symmetric pair-merge cost for distinct `u, v < n`. -/
def unorderedPairDist (n M u v : ℕ) : ℕ :=
  if u < v then pairDist n M u v else pairDist n M v u

lemma unorderedPairDist_symm (n M u v : ℕ) (hne : u ≠ v) :
    unorderedPairDist n M u v = unorderedPairDist n M v u := by
  unfold unorderedPairDist
  split_ifs with h1 h2
  · omega
  · rfl
  · rfl
  · omega

/-- Unified adjacent-arc pigeonhole upper bound: every $k$-subset $U \subseteq \mathrm{Fin}\, n$
    contains two distinct elements with `unorderedPairDist n M ≤ (q - 1) * M + (q + 1) * r + q`. -/
theorem exists_pair_dist_le (n M k : ℕ) (hn : 2 ≤ n) (hMlo : n - 1 ≤ M) (hMn : M ≤ n)
    (hk2 : 2 ≤ k) (hkn : k ≤ n) (U : Finset (Fin n)) (hUcard : U.card = k) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
      unorderedPairDist n M x.val y.val ≤ (n / k - 1) * M + (n / k + 1) * (n % k) + n / k := by
  set q := n / k
  set r := n % k
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hrk : r < k := Nat.mod_lt n (by omega)
  let e : Fin k ↪o Fin n := U.orderEmbOfFin hUcard
  have he_mem : ∀ j : Fin k, e j ∈ U := fun j => Finset.orderEmbOfFin_mem U hUcard j
  have he_mono : ∀ {a b : Fin k}, a < b → (e a).val < (e b).val := fun hab => e.strictMono hab
  -- Cyclic gaps `d 0 = n + u_0 - u_{k-1}` and `d (j + 1) = u_{j + 1} - u_j`
  let u : Fin k → ℕ := fun j => (e j).val
  let d : Fin k → ℕ := fun j =>
    if h0 : j.val = 0 then n + u ⟨0, by omega⟩ - u ⟨k - 1, by omega⟩
    else u j - u ⟨j.val - 1, by omega⟩
  have hu_lt : ∀ j : Fin k, u j < n := fun j => (e j).isLt
  have hu_strict : ∀ i j : Fin k, i.val < j.val → u i < u j := fun i j hij => he_mono hij
  have hd_pos : ∀ j : Fin k, 1 ≤ d j := by
    intro j
    dsimp only [d]
    split_ifs with h0
    · have := hu_lt ⟨k - 1, by omega⟩; omega
    · have := hu_strict ⟨j.val - 1, by omega⟩ j (by dsimp; omega); omega
  -- Helper: prefix sum `∑_{i ≤ j} d i = u j + (n - u_{k-1})`
  have hpref : ∀ m : ℕ, (hm : m < k) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val ≤ m), d i =
        u ⟨m, hm⟩ + n - u ⟨k - 1, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val ≤ 0) = {⟨0, hm⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; exact Fin.ext (by dsimp; omega)
        · intro h; rw [h]
      rw [hfilt, Finset.sum_singleton]
      dsimp only [d]
      simp only [↓reduceDIte]
      have := hu_lt ⟨k - 1, by omega⟩
      omega
    | succ m ih =>
      intro hm
      have hfilt : Finset.univ.filter (fun i : Fin k => i.val ≤ m + 1) =
          insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun i : Fin k => i.val ≤ m)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor <;> intro h
        · by_cases heq : i.val = m + 1
          · left; exact Fin.ext heq
          · right; omega
        · rcases h with rfl | hle
          · simp
          · omega
      have hnot : (⟨m + 1, hm⟩ : Fin k) ∉ Finset.univ.filter (fun i : Fin k => i.val ≤ m) := by
        simp
      rw [hfilt, Finset.sum_insert hnot, ih (by omega)]
      have hd_step : d ⟨m + 1, hm⟩ = u ⟨m + 1, hm⟩ - u ⟨m, by omega⟩ := by
        dsimp only [d]
        simp
      rw [hd_step]
      have hlt_step : u ⟨m, by omega⟩ < u ⟨m + 1, hm⟩ := hu_strict ⟨m, by omega⟩ ⟨m + 1, hm⟩ (by simp)
      have hlast : u ⟨k - 1, by omega⟩ < n := hu_lt ⟨k - 1, by omega⟩
      omega
  have hsum_d : ∑ i : Fin k, d i = n := by
    have hall : (Finset.univ : Finset (Fin k)) = Finset.univ.filter (fun i : Fin k => i.val ≤ k - 1) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := i.isLt
      exact iff_of_true trivial (by omega)
    rw [hall, hpref (k - 1) (by omega)]
    have := hu_lt ⟨k - 1, by omega⟩
    omega
  -- Every index `j` yields a pair with `unorderedPairDist ≤ u j + (d j - 1) * M + 1`
  have hpair_at : ∀ j : Fin k, ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
      unorderedPairDist n M x.val y.val ≤ u j + (d j - 1) * M + 1 := by
    intro j
    by_cases h0 : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [hj]
      refine ⟨e ⟨0, by omega⟩, he_mem _, e ⟨k - 1, by omega⟩, he_mem _, ?_, ?_⟩
      · intro heq
        have := e.injective heq
        have := congrArg Fin.val this; dsimp at this; omega
      · have hlt0 : u ⟨0, by omega⟩ < u ⟨k - 1, by omega⟩ :=
          hu_strict ⟨0, by omega⟩ ⟨k - 1, by omega⟩ (by dsimp; omega)
        unfold unorderedPairDist pairDist
        simp only [u] at hlt0 ⊢
        simp only [hlt0, ↓reduceIte]
        refine le_trans (min_le_right _ _) ?_
        dsimp only [d]
        simp only [↓reduceDIte]
        exact le_rfl
    · refine ⟨e ⟨j.val - 1, by omega⟩, he_mem _, e j, he_mem _, ?_, ?_⟩
      · intro heq
        have := e.injective heq
        have := congrArg Fin.val this; dsimp at this; omega
      · have hltj : u ⟨j.val - 1, by omega⟩ < u j :=
          hu_strict ⟨j.val - 1, by omega⟩ j (by dsimp; omega)
        unfold unorderedPairDist pairDist
        simp only [u] at hltj ⊢
        simp only [hltj, ↓reduceIte]
        refine le_trans (min_le_left _ _) ?_
        dsimp only [d]
        simp only [h0, ↓reduceDIte]
        exact le_rfl
  -- Case split: either some `d j < q`, or all `d j ≥ q` and some `j ≤ r` has `d j = q`!
  by_cases hsmall : ∃ j : Fin k, d j < q
  · obtain ⟨j, hjlt⟩ := hsmall
    obtain ⟨x, hx, y, hy, hne, hle⟩ := hpair_at j
    refine ⟨x, hx, y, hy, hne, le_trans hle ?_⟩
    have huj : u j ≤ n - 1 := by have := hu_lt j; omega
    have hdle : d j - 1 ≤ q - 2 := by omega
    have hq2 : 2 ≤ q := by have := hd_pos j; omega
    have hmul : (d j - 1) * M ≤ (q - 2) * M := Nat.mul_le_mul_right M hdle
    have hstepM : (q - 2) * M + M = (q - 1) * M := by
      zify [hq2, show 1 ≤ q by omega]; ring
    omega
  · push Not at hsmall
    -- All `d i ≥ q`, and `∑ (d i - q) = r`
    have hsum_exc : ∑ i : Fin k, (d i - q) = r := by
      have hadd : ∑ i : Fin k, (d i - q) + ∑ _i : Fin k, q = ∑ i : Fin k, d i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hsmall i)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum_d] at hadd
      omega
    -- There exists `j : Fin k` with `j.val ≤ r` and `d j = q`
    have hex_j : ∃ j : Fin k, j.val ≤ r ∧ d j = q := by
      by_contra hno
      push Not at hno
      let S_r : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val ≤ r)
      have hcard_Sr : S_r.card = r + 1 := by
        rw [← Finset.card_range (r + 1)]
        refine Finset.card_bij (fun (i : Fin k) _ => i.val) ?_ ?_ ?_
        · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          have hmr : m < r + 1 := Finset.mem_range.mp hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      have hsum_Sr : r + 1 ≤ ∑ i ∈ S_r, (d i - q) := by
        calc
          r + 1 = ∑ _i ∈ S_r, 1 := by rw [Finset.sum_const, hcard_Sr, smul_eq_mul, mul_one]
          _ ≤ ∑ i ∈ S_r, (d i - q) := Finset.sum_le_sum fun i hi => by
            have hle : i.val ≤ r := (Finset.mem_filter.mp hi).2
            have hne := hno i hle
            have hge := hsmall i
            omega
      have hle_all : ∑ i ∈ S_r, (d i - q) ≤ ∑ i : Fin k, (d i - q) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    obtain ⟨j, hjle, hdj⟩ := hex_j
    obtain ⟨x, hx, y, hy, hne, hle⟩ := hpair_at j
    refine ⟨x, hx, y, hy, hne, le_trans hle ?_⟩
    -- Bound `u j` via `hpref`: `u j + n - u_{k-1} = ∑_{i ≤ j} d i ≤ (j + 1) * q + r ≤ (r + 1) * q + r`
    let S_j : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val ≤ j.val)
    have hcard_Sj : S_j.card = j.val + 1 := by
      rw [← Finset.card_range (j.val + 1)]
      refine Finset.card_bij (fun (i : Fin k) _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hi).2; omega)
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro m hm
        have hmj : m < j.val + 1 := Finset.mem_range.mp hm
        exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    have hpref_j : ∑ i ∈ S_j, d i = u j + n - u ⟨k - 1, by omega⟩ := hpref j.val j.isLt
    have hSj_sum : ∑ i ∈ S_j, d i = (j.val + 1) * q + ∑ i ∈ S_j, (d i - q) := by
      have h1 : ∑ i ∈ S_j, d i = ∑ i ∈ S_j, (q + (d i - q)) :=
        Finset.sum_congr rfl fun i _ => (Nat.add_sub_of_le (hsmall i)).symm
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, hcard_Sj, smul_eq_mul]
    rw [hSj_sum] at hpref_j
    have hSj_exc : ∑ i ∈ S_j, (d i - q) ≤ r := by
      rw [← hsum_exc]
      exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hlast : u ⟨k - 1, by omega⟩ ≤ n - 1 := by have := hu_lt ⟨k - 1, by omega⟩; omega
    have huj_le : u j ≤ (r + 1) * q + r - 1 := by
      have hjq : (j.val + 1) * q ≤ (r + 1) * q := Nat.mul_le_mul_right q (by omega)
      have hpos_rq : 1 ≤ (r + 1) * q + r := by nlinarith
      omega
    have hmul_comm : (q + 1) * r + q = (r + 1) * q + r := by ring
    rw [hdj] at hle ⊢
    have hpos_rq : 1 ≤ (r + 1) * q + r := by nlinarith
    omega

/-- Optimal $u$-coordinate witness subset of size $k$ in $\mathrm{Fin}\, n$:
    first $r = n \bmod k$ gaps have length $q + 1$, remaining $k - r$ gaps have length $q$,
    with $u_{k - 1} = n - 1$. -/
def optCoord (n k : ℕ) (j : Fin k) : ℕ :=
  let q := n / k
  let r := n % k
  if j.val < r then (j.val + 1) * (q + 1) - 1
  else r * (q + 1) + (j.val - r + 1) * q - 1

lemma optCoord_lt (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) (j : Fin k) :
    optCoord n k j < n := by
  unfold optCoord
  dsimp only
  set q := n / k
  set r := n % k
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hrk : r < k := Nat.mod_lt n (by omega)
  have hj := j.isLt
  split_ifs with hlt
  · have h1 : (j.val + 1) * (q + 1) ≤ r * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
    have h2 : r * (q + 1) ≤ k * q + r := by
      have : r + 1 ≤ k := by omega
      nlinarith
    have hpos : 1 ≤ (j.val + 1) * (q + 1) := by nlinarith
    omega
  · have hle : (j.val - r + 1) * q ≤ (k - r) * q := Nat.mul_le_mul_right q (by omega)
    have hmul : r * (q + 1) + (k - r) * q = n := by
      zify [show r ≤ k by omega]
      have hdivz : (k : ℤ) * q + r = n := by exact_mod_cast hdiv
      linarith
    have hpos : 1 ≤ r * (q + 1) + (j.val - r + 1) * q := by nlinarith
    omega

lemma optCoord_strictMono (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    StrictMono (optCoord n k) := by
  intro a b hab
  unfold optCoord
  dsimp only
  set q := n / k
  set r := n % k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have habv : a.val < b.val := hab
  split_ifs with ha hb hb
  · have : (a.val + 1) * (q + 1) + (q + 1) ≤ (b.val + 1) * (q + 1) := by
      have : a.val + 2 ≤ b.val + 1 := by omega
      nlinarith
    have : 1 ≤ (a.val + 1) * (q + 1) := by nlinarith
    omega
  · have h1 : (a.val + 1) * (q + 1) ≤ r * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
    have h2 : q ≤ (b.val - r + 1) * q := by nlinarith
    have hpos : 1 ≤ (a.val + 1) * (q + 1) := by nlinarith
    omega
  · omega
  · have : (a.val - r + 1) * q + q ≤ (b.val - r + 1) * q := by
      have : a.val - r + 2 ≤ b.val - r + 1 := by omega
      nlinarith
    have hpos : 1 ≤ r * (q + 1) + (a.val - r + 1) * q := by nlinarith
    omega

/-- Optimal $u$-coordinate witness `Finset (Fin n)` of cardinality $k$. -/
def optUSet (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : Finset (Fin n) :=
  Finset.univ.image (fun j : Fin k => ⟨optCoord n k j, optCoord_lt n k hk hkn j⟩)

lemma card_optUSet (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (optUSet n k hk hkn).card = k := by
  unfold optUSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact (optCoord_strictMono n k hk hkn).injective (congrArg Fin.val h)

/-- Lower bound on `unorderedPairDist n M` for every distinct pair in `optUSet n k`
    (valid for all `n - 1 ≤ M ≤ n`, covering both $\mathcal{C}_n$ and $\mathcal{W}_n$). -/
theorem optUSet_pair_dist_ge (n M k : ℕ) (hn : 2 ≤ n) (hMlo : n - 1 ≤ M) (hMhi : M ≤ n)
    (hk : 2 ≤ k) (hkn : k ≤ n) :
    ∀ x ∈ optUSet n k hk hkn, ∀ y ∈ optUSet n k hk hkn, x ≠ y →
      (n / k - 1) * M + (n / k + 1) * (n % k) + n / k ≤ unorderedPairDist n M x.val y.val := by
  set q := n / k with hq_def
  set r := n % k with hr_def
  have hdiv : k * q + r = n := Nat.div_add_mod n k
  have hq1 : 1 ≤ q := Nat.div_pos hkn (by omega)
  have hrk : r < k := Nat.mod_lt n (by omega)
  have hr_bound : (q + 1) * r + q ≤ n := by
    have : r + 1 ≤ k := by omega
    nlinarith
  have hopt_eq : ∀ j : Fin k, optCoord n k j =
      if j.val < r then (j.val + 1) * (q + 1) - 1
      else r * (q + 1) + (j.val - r + 1) * q - 1 := fun j => rfl
  -- It suffices to prove for `a < b` in `Fin k`
  suffices hord : ∀ a b : Fin k, a < b →
      (q - 1) * M + (q + 1) * r + q ≤ pairDist n M (optCoord n k a) (optCoord n k b) by
    intro x hx y hy hne
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hne (by subst h; rfl)
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · have hu : optCoord n k a < optCoord n k b := optCoord_strictMono n k hk hkn hlt
      unfold unorderedPairDist
      simp only [hu, ↓reduceIte]
      exact hord a b hlt
    · have hu : optCoord n k b < optCoord n k a := optCoord_strictMono n k hk hkn hgt
      unfold unorderedPairDist
      simp only [not_lt.mpr (le_of_lt hu), ↓reduceIte]
      exact hord b a hgt
  intro a b hab
  have habv : a.val < b.val := hab
  unfold pairDist
  have hu_lt : optCoord n k a < optCoord n k b := optCoord_strictMono n k hk hkn hab
  have hub_lt : optCoord n k b < n := optCoord_lt n k hk hkn b
  apply le_min
  · -- First branch `A = u_b + (u_b - u_a - 1) * M + 1`
    by_cases hgap : q + 1 ≤ optCoord n k b - optCoord n k a
    · have h1 : q * M ≤ (optCoord n k b - optCoord n k a - 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      have hub1 : 1 ≤ optCoord n k b := by omega
      have hMq : (q - 1) * M + M = q * M := by
        zify [hq1]; ring
      omega
    · -- Gap `u_b - u_a ≤ q` forces `r ≤ b.val` and `u_b - u_a = q` and `u_b ≥ u_r`!
      have hge_q : q ≤ optCoord n k b - optCoord n k a := by
        rw [hopt_eq a, hopt_eq b]
        split_ifs with hb ha ha
        · have : (a.val + 1) * (q + 1) + (q + 1) ≤ (b.val + 1) * (q + 1) := by
            have : a.val + 2 ≤ b.val + 1 := by omega
            nlinarith
          have : 1 ≤ (a.val + 1) * (q + 1) := by nlinarith
          omega
        · omega
        · have h1 : (a.val + 1) * (q + 1) ≤ r * (q + 1) := Nat.mul_le_mul_right (q + 1) (by omega)
          have h2 : q ≤ (b.val - r + 1) * q := Nat.le_mul_of_pos_left q (by omega)
          have : 1 ≤ (a.val + 1) * (q + 1) := by nlinarith
          omega
        · have : (a.val - r + 1) * q + q ≤ (b.val - r + 1) * q := by
            have : a.val - r + 2 ≤ b.val - r + 1 := by omega
            nlinarith
          have : 1 ≤ r * (q + 1) + (a.val - r + 1) * q := by nlinarith
          omega
      have hrb : r ≤ b.val := by
        by_contra hblt
        have halt : a.val < r := by omega
        have hgap_big : q + 1 ≤ optCoord n k b - optCoord n k a := by
          rw [hopt_eq a, hopt_eq b]
          simp only [halt, show b.val < r by omega, ↓reduceIte]
          have : (a.val + 1) * (q + 1) + (q + 1) ≤ (b.val + 1) * (q + 1) := by
            have : a.val + 2 ≤ b.val + 1 := by omega
            nlinarith
          have : 1 ≤ (a.val + 1) * (q + 1) := by nlinarith
          omega
        omega
      have hub_ge : (q + 1) * r + q - 1 ≤ optCoord n k b := by
        rw [hopt_eq b]
        have hnot : ¬ b.val < r := by omega
        simp only [hnot, ↓reduceIte]
        have : q ≤ (b.val - r + 1) * q := by nlinarith
        have : r * (q + 1) = (q + 1) * r := mul_comm _ _
        omega
      have hmul : (q - 1) * M ≤ (optCoord n k b - optCoord n k a - 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      omega
  · -- Second branch `B = u_a + (n + u_a - u_b - 1) * M + 1`
    by_cases hr0 : r = 0
    · -- `r = 0`: `u_a ≥ q - 1` and `n + u_a - u_b ≥ q` (since `u_b ≤ n - 1` and `u_a ≥ q - 1`)
      have hua_ge : q - 1 ≤ optCoord n k a := by
        rw [hopt_eq a]
        simp only [hr0, Nat.not_lt_zero, ↓reduceIte, zero_mul, Nat.sub_zero, zero_add]
        have : q ≤ (a.val + 1) * q := by nlinarith
        omega
      have hgap_wrap : q ≤ n + optCoord n k a - optCoord n k b := by omega
      have hmul : (q - 1) * M ≤ (n + optCoord n k a - optCoord n k b - 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      rw [hr0]
      omega
    · -- `r > 0`: `u_0 = q`, so `u_a ≥ q`, hence `n + u_a - u_b ≥ q + 1`!
      have hua_ge : q ≤ optCoord n k a := by
        rw [hopt_eq a]
        split_ifs with ha
        · have : q + 1 ≤ (a.val + 1) * (q + 1) := Nat.le_mul_of_pos_left (q + 1) (by omega)
          omega
        · have : q + 1 ≤ r * (q + 1) := Nat.le_mul_of_pos_left (q + 1) (by omega)
          have : q ≤ (a.val - r + 1) * q := Nat.le_mul_of_pos_left q (by omega)
          omega
      have hgap_wrap : q + 1 ≤ n + optCoord n k a - optCoord n k b := by omega
      have hmul : q * M ≤ (n + optCoord n k a - optCoord n k b - 1) * M :=
        Nat.mul_le_mul_right M (by omega)
      have hMq : (q - 1) * M + M = q * M := by zify [hq1]; ring
      omega

/-! ### Exact Pair-Distance Characterization & Compression Law on $\mathcal{C}_n$ -/

/-- Reverse-cyclic coordinate `uC n x = (n - x) mod n` on $\mathcal{C}_n$. -/
def uC (n : ℕ) (x : Fin n) : ℕ :=
  (n - x.val) % n

lemma uC_lt (n : ℕ) (hn : 2 ≤ n) (x : Fin n) : uC n x < n :=
  Nat.mod_lt _ (by omega)

lemma uC_injective (n : ℕ) (_hn : 2 ≤ n) : Function.Injective (uC n) := by
  intro x y h
  unfold uC at h
  apply Fin.ext
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
  · omega
  · rw [hx, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [hy, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h; omega

lemma uC_zero_iff (n : ℕ) (_hn : 2 ≤ n) (x : Fin n) : uC n x = 0 ↔ x.val = 0 := by
  unfold uC
  constructor
  · intro h
    by_contra hx
    rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro hx; rw [hx, Nat.sub_zero, Nat.mod_self]

lemma uC_b (n : ℕ) (hn : 2 ≤ n) (x : Fin n) :
    uC n ((CernyDFA n hn).δ x true) = if uC n x = 0 then n - 1 else uC n x - 1 := by
  simp only [CernyDFA, uC]
  by_cases hx0 : x.val = 0
  · simp [hx0, Nat.mod_eq_of_lt (show 1 < n by omega), Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  · by_cases hxn : x.val + 1 = n
    · have h1 : (x.val + 1) % n = 0 := by rw [hxn, Nat.mod_self]
      have h2 : (n - x.val) % n = 1 := by rw [show n - x.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp [h1, h2]
    · have hlt : x.val + 1 < n := by omega
      have hne : n - x.val ≠ 0 := by omega
      simp only [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n - (x.val + 1) < n by omega),
        Nat.mod_eq_of_lt (show n - x.val < n by omega), hne, ↓reduceIte]
      omega

lemma uC_a (n : ℕ) (hn : 2 ≤ n) (x : Fin n) :
    uC n ((CernyDFA n hn).δ x false) = if uC n x = 0 then n - 1 else uC n x := by
  simp only [CernyDFA]
  by_cases hx0 : x.val = 0
  · have hu0 : uC n x = 0 := (uC_zero_iff n hn x).mpr hx0
    rw [hu0]
    simp only [hx0, ↓reduceIte, uC]
    exact Nat.mod_eq_of_lt (by omega)
  · have hu0 : uC n x ≠ 0 := fun h => hx0 ((uC_zero_iff n hn x).mp h)
    simp [hx0, hu0]

/-- 1-Lipschitz potential step on $\mathcal{C}_n$. -/
lemma cerny_pairDist_step (n : ℕ) (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) (c : Bool) :
    (CernyDFA n hn).δ x c = (CernyDFA n hn).δ y c →
      unorderedPairDist n n (uC n x) (uC n y) = 1 := by
  intro heq
  cases c with
  | true =>
    exfalso
    have hinj := (cerny_b_pow_bijective n hn 1).1
    exact hxy (hinj heq)
  | false =>
    -- Unique merged pair of `a` is `{0, 1}`, i.e. `uC = {0, n - 1}`
    have hcases : (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) := by
      simp only [CernyDFA] at heq
      split_ifs at heq with hx0 hy0 hy0
      · exfalso; exact hxy (Fin.ext (by omega))
      · left; exact ⟨hx0, (congrArg Fin.val heq).symm⟩
      · right; exact ⟨congrArg Fin.val heq, hy0⟩
      · exfalso; exact hxy heq
    rcases hcases with ⟨hx0, hy1⟩ | ⟨hx1, hy0⟩
    · have hux : uC n x = 0 := (uC_zero_iff n hn x).mpr hx0
      have huy : uC n y = n - 1 := by unfold uC; rw [hy1]; exact Nat.mod_eq_of_lt (by omega)
      rw [hux, huy]
      unfold unorderedPairDist pairDist
      simp only [show 0 < n - 1 by omega, ↓reduceIte, Nat.add_zero]
      have h0 : n - (n - 1) - 1 = 0 := by omega
      rw [h0]
      simp only [zero_mul, zero_add]
      omega
    · have hux : uC n x = n - 1 := by unfold uC; rw [hx1]; exact Nat.mod_eq_of_lt (by omega)
      have huy : uC n y = 0 := (uC_zero_iff n hn y).mpr hy0
      rw [hux, huy]
      unfold unorderedPairDist pairDist
      simp only [show ¬ n - 1 < 0 by omega, ↓reduceIte, Nat.add_zero]
      have h0 : n - (n - 1) - 1 = 0 := by omega
      rw [h0]
      simp only [zero_mul, zero_add]
      omega

lemma cerny_pairDist_lipschitz (n : ℕ) (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) (c : Bool)
    (hnext : (CernyDFA n hn).δ x c ≠ (CernyDFA n hn).δ y c) :
    unorderedPairDist n n (uC n x) (uC n y) ≤
      unorderedPairDist n n (uC n ((CernyDFA n hn).δ x c)) (uC n ((CernyDFA n hn).δ y c)) + 1 := by
  have hune : uC n x ≠ uC n y := fun h => hxy (uC_injective n hn h)
  suffices hord : ∀ p q : Fin n, uC n p < uC n q →
      (CernyDFA n hn).δ p c ≠ (CernyDFA n hn).δ q c →
      pairDist n n (uC n p) (uC n q) ≤
        unorderedPairDist n n (uC n ((CernyDFA n hn).δ p c)) (uC n ((CernyDFA n hn).δ q c)) + 1 by
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · unfold unorderedPairDist
      simp only [hlt, ↓reduceIte]
      exact hord x y hlt hnext
    · rw [unorderedPairDist_symm n n (uC n x) (uC n y) hune,
        unorderedPairDist_symm n n _ _ (fun h => hnext (uC_injective n hn h))]
      unfold unorderedPairDist
      simp only [hgt, ↓reduceIte]
      exact hord y x hgt hnext.symm
  intro p q hpq hpq_next
  have hu₂lt : uC n q < n := uC_lt n hn q
  cases c with
  | true =>
    rw [uC_b, uC_b]
    generalize hu₁_def : uC n p = u₁ at hpq ⊢
    generalize hu₂_def : uC n q = u₂ at hpq hu₂lt ⊢
    by_cases hu1 : u₁ = 0
    · have hu2ne : u₂ ≠ 0 := by omega
      simp only [hu1, ↓reduceIte, hu2ne]
      have hlt' : u₂ - 1 < n - 1 := by omega
      unfold unorderedPairDist pairDist
      simp only [show ¬ n - 1 < u₂ - 1 by omega, ↓reduceIte]
      have hA : (n - 1) + (n - 1 - (u₂ - 1) - 1) * n + 1 + 1 ≥ 0 + (n + 0 - u₂ - 1) * n + 1 := by
        simp only [Nat.add_zero, Nat.zero_add]
        have h1 : n - 1 - (u₂ - 1) - 1 = n - u₂ - 1 := by omega
        rw [h1]; omega
      have hB : (u₂ - 1) + (n + (u₂ - 1) - (n - 1) - 1) * n + 1 + 1 =
          u₂ + (u₂ - 0 - 1) * n + 1 := by
        simp only [Nat.sub_zero]
        have h1 : n + (u₂ - 1) - (n - 1) - 1 = u₂ - 1 := by omega
        rw [h1]; omega
      omega
    · have hu2ne : u₂ ≠ 0 := by omega
      simp only [hu1, hu2ne, ↓reduceIte]
      have hlt' : u₁ - 1 < u₂ - 1 := by omega
      unfold unorderedPairDist pairDist
      simp only [hlt', ↓reduceIte]
      have h1 : u₂ - 1 - (u₁ - 1) - 1 = u₂ - u₁ - 1 := by omega
      have h2 : n + (u₁ - 1) - (u₂ - 1) - 1 = n + u₁ - u₂ - 1 := by omega
      rw [h1, h2]
      omega
  | false =>
    rw [uC_a, uC_a]
    by_cases hu1 : uC n p = 0
    · have hu2ne : uC n q ≠ 0 := by omega
      have hu2_lt_last : uC n q < n - 1 := by
        by_contra hge
        have hu2eq : uC n q = n - 1 := by omega
        apply hpq_next
        apply uC_injective n hn
        rw [uC_a, uC_a]
        simp [hu1, hu2eq]
      generalize hu₁_def : uC n p = u₁ at hpq hu1 ⊢
      generalize hu₂_def : uC n q = u₂ at hpq hu₂lt hu2ne hu2_lt_last ⊢
      simp only [hu1, ↓reduceIte, hu2ne]
      unfold unorderedPairDist pairDist
      simp only [not_lt.mpr (le_of_lt hu2_lt_last), ↓reduceIte]
      have hA : (n - 1) + (n - 1 - u₂ - 1) * n + 1 + 1 ≥ 0 + (n + 0 - u₂ - 1) * n + 1 := by
        simp only [Nat.add_zero, Nat.zero_add]
        have h1 : n - 1 - u₂ - 1 + 1 = n - u₂ - 1 := by omega
        have hmul : (n - 1 - u₂ - 1) * n + n = (n - u₂ - 1) * n := by
          rw [← h1]; ring
        omega
      have hB : u₂ + (n + u₂ - (n - 1) - 1) * n + 1 + 1 ≥ u₂ + (u₂ - 0 - 1) * n + 1 := by
        simp only [Nat.sub_zero]
        have h1 : n + u₂ - (n - 1) - 1 = u₂ := by omega
        rw [h1]
        have : (u₂ - 1) * n ≤ u₂ * n := Nat.mul_le_mul_right n (by omega)
        omega
      omega
    · have hu2ne : uC n q ≠ 0 := by omega
      simp only [hu1, hu2ne, ↓reduceIte]
      unfold unorderedPairDist
      simp only [hpq, ↓reduceIte]
      omega

/-- Exact lower bound: any word merging `x ≠ y` in $\mathcal{C}_n$ has length $\ge V_{\mathcal{C}}(u(x), u(y))$. -/
theorem cerny_pair_merge_lower (n : ℕ) (hn : 2 ≤ n) (w : List Bool) :
    ∀ x y : Fin n, x ≠ y → evalWord (CernyDFA n hn) x w = evalWord (CernyDFA n hn) y w →
      unorderedPairDist n n (uC n x) (uC n y) ≤ w.length := by
  induction w with
  | nil =>
    intro x y hne heq
    exact absurd heq hne
  | cons c t ih =>
    intro x y hne heq
    rw [evalWord_cons, evalWord_cons] at heq
    rw [List.length_cons]
    by_cases hstep : (CernyDFA n hn).δ x c = (CernyDFA n hn).δ y c
    · have h1 := cerny_pairDist_step n hn x y hne c hstep
      omega
    · have hlip := cerny_pairDist_lipschitz n hn x y hne c hstep
      have hih := ih _ _ hstep heq
      omega

/-- Explicit word `b^t (a b^{n-1})^{d - 1} a` merging any pair at `(u_y = t, cyclic gap = d)` in $\mathcal{C}_n$. -/
def cernyGapWord (n t d : ℕ) : List Bool :=
  List.replicate t true ++ (List.replicate (d - 1) (false :: List.replicate (n - 1) true)).flatten ++ [false]

lemma cernyGapWord_length (n t d : ℕ) (hn : 2 ≤ n) (_hd : 1 ≤ d) :
    (cernyGapWord n t d).length = t + (d - 1) * n + 1 := by
  simp only [cernyGapWord, List.length_append, List.length_replicate, List.length_flatten,
    List.map_replicate, List.sum_replicate, List.length_cons, List.length_nil, smul_eq_mul]
  have : n - 1 + 1 = n := by omega
  rw [this]

lemma cerny_gap_iter (n : ℕ) (hn : 2 ≤ n) (r : ℕ) :
    ∀ (d : ℕ) (_hd : 1 ≤ d) (hdr : d + r < n),
      evalWord (CernyDFA n hn) ⟨0, by omega⟩
        ((List.replicate r (false :: List.replicate (n - 1) true)).flatten) = ⟨0, by omega⟩ ∧
      evalWord (CernyDFA n hn) ⟨d + r, hdr⟩
        ((List.replicate r (false :: List.replicate (n - 1) true)).flatten) = ⟨d, by omega⟩ := by
  induction r with
  | zero =>
    intro d _ _; simp
  | succ r ih =>
    intro d hd hdr
    rw [List.replicate_succ, List.flatten_cons, evalWord_append, evalWord_append]
    have h0step : evalWord (CernyDFA n hn) ⟨0, by omega⟩ (false :: List.replicate (n - 1) true) =
        ⟨0, by omega⟩ := by
      rw [evalWord_cons]
      have ha : (CernyDFA n hn).δ ⟨0, by omega⟩ false = ⟨1, by omega⟩ := by simp [CernyDFA]
      rw [ha]
      apply Fin.ext
      rw [cerny_eval_b_pred]
      simp
    have hdstep : evalWord (CernyDFA n hn) ⟨d + (r + 1), hdr⟩ (false :: List.replicate (n - 1) true) =
        ⟨d + r, by omega⟩ := by
      rw [evalWord_cons]
      have ha : (CernyDFA n hn).δ ⟨d + (r + 1), hdr⟩ false = ⟨d + (r + 1), hdr⟩ := by
        simp [CernyDFA]
      rw [ha]
      apply Fin.ext
      rw [cerny_eval_b_pred]
      simp
    rw [h0step, hdstep]
    exact ih d hd (by omega)

/-- Explicit upper-bound merging word achieving `unorderedPairDist n n (uC x) (uC y)` on $\mathcal{C}_n$. -/
theorem cerny_pair_merge_upper (n : ℕ) (hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ w : List Bool, w.length = unorderedPairDist n n (uC n x) (uC n y) ∧
      evalWord (CernyDFA n hn) x w = evalWord (CernyDFA n hn) y w := by
  -- Helper: given any `p ≠ q`, `cernyGapWord n (uC n q) ((uC n q + n - uC n p) % n)` merges `p` and `q`
  have hmerge : ∀ p q : Fin n, p ≠ q →
      let t := uC n q
      let d := if uC n p < uC n q then uC n q - uC n p else n + uC n q - uC n p
      (cernyGapWord n t d).length = t + (d - 1) * n + 1 ∧
      evalWord (CernyDFA n hn) p (cernyGapWord n t d) =
        evalWord (CernyDFA n hn) q (cernyGapWord n t d) := by
    intro p q hpq
    dsimp only
    set t := uC n q
    set d := if uC n p < uC n q then uC n q - uC n p else n + uC n q - uC n p
    have hup_lt := uC_lt n hn p
    have huq_lt := uC_lt n hn q
    have hune : uC n p ≠ uC n q := fun h => hpq (uC_injective n hn h)
    have hd1 : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hdn : d < n := by dsimp only [d]; split_ifs <;> omega
    refine ⟨cernyGapWord_length n t d hn hd1, ?_⟩
    unfold cernyGapWord
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
    -- After `b^t`, `q` lands at `0` and `p` lands at `d`!
    have hq_bt : evalWord (CernyDFA n hn) q (List.replicate t true) = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [cerny_eval_b_pow]
      dsimp only [t, uC]
      by_cases hq0 : q.val = 0
      · simp [hq0]
      · rw [Nat.mod_eq_of_lt (show n - q.val < n by omega),
            show q.val + (n - q.val) = n by omega, Nat.mod_self]
    have hp_bt : evalWord (CernyDFA n hn) p (List.replicate t true) = ⟨d, hdn⟩ := by
      apply Fin.ext
      rw [cerny_eval_b_pow]
      -- Verify `(p + t) % n = d` using `(p + uC p) % n = 0` and `(q + uC q) % n = 0`
      have hpu : (p.val + uC n p) % n = 0 := by
        dsimp only [uC]
        by_cases hp0 : p.val = 0
        · simp [hp0]
        · rw [Nat.mod_eq_of_lt (show n - p.val < n by omega),
              show p.val + (n - p.val) = n by omega, Nat.mod_self]
      have hdu : (d + uC n p) % n = t := by
        dsimp only [d]
        split_ifs with hlt
        · rw [show uC n q - uC n p + uC n p = t by omega, Nat.mod_eq_of_lt huq_lt]
        · rw [show n + uC n q - uC n p + uC n p = n + t by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt huq_lt]
      have hsum : (p.val + t) % n = d := by
        have h1 : (p.val + t) % n = (p.val + (d + uC n p)) % n := by
          conv_lhs => rw [← hdu]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [h1, show p.val + (d + uC n p) = d + (p.val + uC n p) by omega,
          Nat.add_mod, hpu, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hdn]
      exact hsum
    rw [hq_bt, hp_bt]
    have hiter := cerny_gap_iter n hn (d - 1) 1 le_rfl (by omega)
    have h1d : (⟨1 + (d - 1), by omega⟩ : Fin n) = ⟨d, hdn⟩ := Fin.ext (by dsimp; omega)
    rw [h1d] at hiter
    rw [hiter.1, hiter.2]
    simp [CernyDFA]
  have hune : uC n x ≠ uC n y := fun h => hxy (uC_injective n hn h)
  rcases lt_or_gt_of_ne hune with hlt | hgt
  · have hA := hmerge x y hxy
    have hB := hmerge y x hxy.symm
    simp only [hlt, ↓reduceIte, not_lt.mpr (le_of_lt hlt)] at hA hB
    unfold unorderedPairDist pairDist
    simp only [hlt, ↓reduceIte]
    by_cases hmin : uC n y + (uC n y - uC n x - 1) * n + 1 ≤
        uC n x + (n + uC n x - uC n y - 1) * n + 1
    · rw [min_eq_left hmin]
      exact ⟨_, hA.1, hA.2⟩
    · rw [min_eq_right (le_of_not_ge hmin)]
      exact ⟨_, hB.1, hB.2.symm⟩
  · have hA := hmerge y x hxy.symm
    have hB := hmerge x y hxy
    simp only [hgt, ↓reduceIte, not_lt.mpr (le_of_lt hgt)] at hA hB
    unfold unorderedPairDist pairDist
    simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
    by_cases hmin : uC n x + (uC n x - uC n y - 1) * n + 1 ≤
        uC n y + (n + uC n y - uC n x - 1) * n + 1
    · rw [min_eq_left hmin]
      exact ⟨_, hA.1, hA.2.symm⟩
    · rw [min_eq_right (le_of_not_ge hmin)]
      exact ⟨_, hB.1, hB.2⟩

/-- **Exact All-$(n, k)$ Compression Law on $\mathcal{C}_n$:**
    For every $n \ge 2$ and $2 \le k \le n$, every $k$-subset of $\mathcal{C}_n$ compresses in
    length $\le c_{\max}(\mathcal{C}_n, k)$, and there exists an explicit $k$-subset requiring
    exact minimum compression length $c_{\max}(\mathcal{C}_n, k)$. -/
theorem cerny_cmax_exact (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (∀ S : Finset (Fin n), S.card = k →
      ∃ w : List Bool, w.length ≤ cmaxCerny n k ∧ IsCompWord (CernyDFA n hn) S w) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ w : List Bool, IsCompWord (CernyDFA n hn) S w → cmaxCerny n k ≤ w.length) := by
  have hqr := cmaxCerny_eq_qr n k (by omega) hkn
  constructor
  · intro S hScard
    let fU : Fin n → Fin n := fun x => ⟨uC n x, uC_lt n hn x⟩
    have hfU_inj : Function.Injective fU := fun a b h => uC_injective n hn (congrArg Fin.val h)
    let U : Finset (Fin n) := S.image fU
    have hUcard : U.card = k := by rw [Finset.card_image_of_injective _ hfU_inj, hScard]
    obtain ⟨ux, hux, uy, huy, hune, hle⟩ :=
      exists_pair_dist_le n n k hn (by omega) le_rfl hk hkn U hUcard
    rcases Finset.mem_image.mp hux with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp huy with ⟨y, hyS, rfl⟩
    have hxy : x ≠ y := fun h => hune (by subst h; rfl)
    obtain ⟨w, hwlen, hweq⟩ := cerny_pair_merge_upper n hn x y hxy
    refine ⟨w, ?_, ?_⟩
    · rw [hwlen, hqr]; exact hle
    · rw [isCompWord_iff_exists_pair]
      exact ⟨x, hxS, y, hyS, hxy, hweq⟩
  · -- Preimage of `optUSet n k` under the involution `uC`!
    let invU : Fin n → Fin n := fun u => ⟨(n - u.val) % n, Nat.mod_lt _ (by omega)⟩
    have hinvU : ∀ u : Fin n, uC n (invU u) = u.val := by
      intro u
      unfold uC invU
      dsimp only
      by_cases hu0 : u.val = 0
      · simp [hu0]
      · rw [Nat.mod_eq_of_lt (show n - u.val < n by omega),
            show n - (n - u.val) = u.val by omega, Nat.mod_eq_of_lt u.isLt]
    have hinvU_inj : Function.Injective invU := by
      intro a b h
      apply Fin.ext
      have := congrArg (uC n) h
      rwa [hinvU a, hinvU b] at this
    let Sopt : Finset (Fin n) := (optUSet n k hk hkn).image invU
    refine ⟨Sopt, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinvU_inj, card_optUSet]
    · intro w hw
      rw [isCompWord_iff_exists_pair] at hw
      obtain ⟨x, hx, y, hy, hxy, hweq⟩ := hw
      rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
      have hune : ux ≠ uy := fun h => hxy (by subst h; rfl)
      have hlow := cerny_pair_merge_lower n hn w _ _ hxy hweq
      rw [hinvU ux, hinvU uy] at hlow
      have hopt := optUSet_pair_dist_ge n n k hn (by omega) le_rfl hk hkn ux hux uy huy hune
      rw [hqr]
      exact le_trans hopt hlow

/-! ### Exact Pair-Distance Characterization & Compression Law on $\mathcal{W}_n$ -/

/-- Reverse coordinate `uW n x = n - 1 - x` on $\mathcal{W}_n$. -/
def uW (n : ℕ) (x : Fin n) : ℕ :=
  n - 1 - x.val

lemma uW_lt (n : ℕ) (_hn : 3 ≤ n) (x : Fin n) : uW n x < n := by
  unfold uW; omega

lemma uW_injective (n : ℕ) (_hn : 3 ≤ n) : Function.Injective (uW n) := by
  intro x y h
  unfold uW at h
  apply Fin.ext
  omega

lemma uW_b (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    uW n ((WielandtDFA n hn).δ x true) = if uW n x = 0 then n - 1 else uW n x - 1 := by
  simp only [WielandtDFA, uW]
  by_cases hxn : x.val + 1 = n
  · have h1 : (x.val + 1) % n = 0 := by rw [hxn, Nat.mod_self]
    have h2 : n - 1 - x.val = 0 := by omega
    simp [h1, h2]
  · have hlt : x.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hne : n - 1 - x.val ≠ 0 := by omega
    simp [hne]; omega

lemma uW_a (n : ℕ) (hn : 3 ≤ n) (x : Fin n) :
    uW n ((WielandtDFA n hn).δ x false) = if uW n x = 0 then n - 2 else uW n x - 1 := by
  simp only [WielandtDFA, uW]
  by_cases hlt : x.val + 1 < n
  · have hne : n - 1 - x.val ≠ 0 := by omega
    simp [hlt, hne]; omega
  · have h0 : n - 1 - x.val = 0 := by omega
    simp [hlt, h0]; omega

lemma wielandt_pairDist_step (n : ℕ) (hn : 3 ≤ n) (x y : Fin n) (hxy : x ≠ y) (c : Bool) :
    (WielandtDFA n hn).δ x c = (WielandtDFA n hn).δ y c →
      unorderedPairDist n (n - 1) (uW n x) (uW n y) = 1 := by
  intro heq
  cases c with
  | true =>
    exfalso
    exact hxy ((wielandt_b_pow_bijective n hn 1).1 heq)
  | false =>
    -- Unique merged pair of `a` in `W_n` is `{0, n - 1}`, i.e. `uW = {n - 1, 0}`
    have hcases : (x.val = 0 ∧ y.val = n - 1) ∨ (x.val = n - 1 ∧ y.val = 0) := by
      simp only [WielandtDFA] at heq
      split_ifs at heq with hx hy hy
      · exfalso; exact hxy (Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      · left; exact ⟨by have := congrArg Fin.val heq; dsimp at this; omega, by omega⟩
      · right; exact ⟨by omega, by have := congrArg Fin.val heq; dsimp at this; omega⟩
      · exfalso; exact hxy (Fin.ext (by omega))
    rcases hcases with ⟨hx0, hyn⟩ | ⟨hxn, hy0⟩
    · have hux : uW n x = n - 1 := by unfold uW; omega
      have huy : uW n y = 0 := by unfold uW; omega
      rw [hux, huy]
      unfold unorderedPairDist pairDist
      simp only [show ¬ n - 1 < 0 by omega, ↓reduceIte, Nat.add_zero]
      have h0 : n - (n - 1) - 1 = 0 := by omega
      rw [h0]
      simp only [zero_mul, zero_add]
      omega
    · have hux : uW n x = 0 := by unfold uW; omega
      have huy : uW n y = n - 1 := by unfold uW; omega
      rw [hux, huy]
      unfold unorderedPairDist pairDist
      simp only [show 0 < n - 1 by omega, ↓reduceIte, Nat.add_zero]
      have h0 : n - (n - 1) - 1 = 0 := by omega
      rw [h0]
      simp only [zero_mul, zero_add]
      omega

lemma wielandt_pairDist_lipschitz (n : ℕ) (hn : 3 ≤ n) (x y : Fin n) (hxy : x ≠ y) (c : Bool)
    (hnext : (WielandtDFA n hn).δ x c ≠ (WielandtDFA n hn).δ y c) :
    unorderedPairDist n (n - 1) (uW n x) (uW n y) ≤
      unorderedPairDist n (n - 1) (uW n ((WielandtDFA n hn).δ x c))
        (uW n ((WielandtDFA n hn).δ y c)) + 1 := by
  have hune : uW n x ≠ uW n y := fun h => hxy (uW_injective n hn h)
  suffices hord : ∀ p q : Fin n, uW n p < uW n q →
      (WielandtDFA n hn).δ p c ≠ (WielandtDFA n hn).δ q c →
      pairDist n (n - 1) (uW n p) (uW n q) ≤
        unorderedPairDist n (n - 1) (uW n ((WielandtDFA n hn).δ p c))
          (uW n ((WielandtDFA n hn).δ q c)) + 1 by
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · unfold unorderedPairDist
      simp only [hlt, ↓reduceIte]
      exact hord x y hlt hnext
    · rw [unorderedPairDist_symm n (n - 1) (uW n x) (uW n y) hune,
        unorderedPairDist_symm n (n - 1) _ _ (fun h => hnext (uW_injective n hn h))]
      unfold unorderedPairDist
      simp only [hgt, ↓reduceIte]
      exact hord y x hgt hnext.symm
  intro p q hpq hpq_next
  have hu₂lt : uW n q < n := uW_lt n hn q
  cases c with
  | true =>
    rw [uW_b, uW_b]
    generalize hu₁_def : uW n p = u₁ at hpq ⊢
    generalize hu₂_def : uW n q = u₂ at hpq hu₂lt ⊢
    by_cases hu1 : u₁ = 0
    · have hu2ne : u₂ ≠ 0 := by omega
      simp only [hu1, ↓reduceIte, hu2ne]
      unfold unorderedPairDist pairDist
      simp only [show ¬ n - 1 < u₂ - 1 by omega, ↓reduceIte]
      have hA : (n - 1) + (n - 1 - (u₂ - 1) - 1) * (n - 1) + 1 + 1 ≥
          0 + (n + 0 - u₂ - 1) * (n - 1) + 1 := by
        simp only [Nat.add_zero, Nat.zero_add]
        have h1 : n - 1 - (u₂ - 1) - 1 = n - u₂ - 1 := by omega
        rw [h1]; omega
      have hB : (u₂ - 1) + (n + (u₂ - 1) - (n - 1) - 1) * (n - 1) + 1 + 1 =
          u₂ + (u₂ - 0 - 1) * (n - 1) + 1 := by
        simp only [Nat.sub_zero]
        have h1 : n + (u₂ - 1) - (n - 1) - 1 = u₂ - 1 := by omega
        rw [h1]; omega
      omega
    · have hu2ne : u₂ ≠ 0 := by omega
      simp only [hu1, hu2ne, ↓reduceIte]
      have hlt' : u₁ - 1 < u₂ - 1 := by omega
      unfold unorderedPairDist pairDist
      simp only [hlt', ↓reduceIte]
      have h1 : u₂ - 1 - (u₁ - 1) - 1 = u₂ - u₁ - 1 := by omega
      have h2 : n + (u₁ - 1) - (u₂ - 1) - 1 = n + u₁ - u₂ - 1 := by omega
      rw [h1, h2]
      omega
  | false =>
    rw [uW_a, uW_a]
    by_cases hu1 : uW n p = 0
    · have hu2ne : uW n q ≠ 0 := by omega
      have hu2_lt_last : uW n q < n - 1 := by
        by_contra hge
        have hu2eq : uW n q = n - 1 := by omega
        apply hpq_next
        apply uW_injective n hn
        rw [uW_a, uW_a]
        simp only [hu1, hu2eq, ↓reduceIte, show n - 1 ≠ 0 by omega]
        omega
      generalize hu₁_def : uW n p = u₁ at hpq hu1 ⊢
      generalize hu₂_def : uW n q = u₂ at hpq hu₂lt hu2ne hu2_lt_last ⊢
      simp only [hu1, ↓reduceIte, hu2ne]
      unfold unorderedPairDist pairDist
      simp only [show ¬ n - 2 < u₂ - 1 by omega, ↓reduceIte]
      have hA : (n - 2) + (n - 2 - (u₂ - 1) - 1) * (n - 1) + 1 + 1 =
          0 + (n + 0 - u₂ - 1) * (n - 1) + 1 := by
        simp only [Nat.add_zero, Nat.zero_add]
        have h1 : n - 2 - (u₂ - 1) - 1 + 1 = n - u₂ - 1 := by omega
        have hmul : (n - 2 - (u₂ - 1) - 1) * (n - 1) + (n - 1) = (n - u₂ - 1) * (n - 1) := by
          rw [← h1]; ring
        omega
      have hB : (u₂ - 1) + (n + (u₂ - 1) - (n - 2) - 1) * (n - 1) + 1 + 1 ≥
          u₂ + (u₂ - 0 - 1) * (n - 1) + 1 := by
        simp only [Nat.sub_zero]
        have h1 : n + (u₂ - 1) - (n - 2) - 1 = u₂ := by omega
        rw [h1]
        have : (u₂ - 1) * (n - 1) ≤ u₂ * (n - 1) := Nat.mul_le_mul_right (n - 1) (by omega)
        omega
      omega
    · have hu2ne : uW n q ≠ 0 := by omega
      simp only [hu1, hu2ne, ↓reduceIte]
      have hlt' : uW n p - 1 < uW n q - 1 := by omega
      unfold unorderedPairDist pairDist
      simp only [hlt', ↓reduceIte]
      have h1 : uW n q - 1 - (uW n p - 1) - 1 = uW n q - uW n p - 1 := by omega
      have h2 : n + (uW n p - 1) - (uW n q - 1) - 1 = n + uW n p - uW n q - 1 := by omega
      rw [h1, h2]
      omega

theorem wielandt_pair_merge_lower (n : ℕ) (hn : 3 ≤ n) (w : List Bool) :
    ∀ x y : Fin n, x ≠ y → evalWord (WielandtDFA n hn) x w = evalWord (WielandtDFA n hn) y w →
      unorderedPairDist n (n - 1) (uW n x) (uW n y) ≤ w.length := by
  induction w with
  | nil =>
    intro x y hne heq
    exact absurd heq hne
  | cons c t ih =>
    intro x y hne heq
    rw [evalWord_cons, evalWord_cons] at heq
    rw [List.length_cons]
    by_cases hstep : (WielandtDFA n hn).δ x c = (WielandtDFA n hn).δ y c
    · have h1 := wielandt_pairDist_step n hn x y hne c hstep
      omega
    · have hlip := wielandt_pairDist_lipschitz n hn x y hne c hstep
      have hih := ih _ _ hstep heq
      omega

/-- Explicit word `b^t (a b^{n-2})^{d - 1} a` merging any pair on $\mathcal{W}_n$. -/
def wielandtGapWord (n t d : ℕ) : List Bool :=
  List.replicate t true ++ (List.replicate (d - 1) (false :: List.replicate (n - 2) true)).flatten ++ [false]

lemma wielandtGapWord_length (n t d : ℕ) (hn : 3 ≤ n) (_hd : 1 ≤ d) :
    (wielandtGapWord n t d).length = t + (d - 1) * (n - 1) + 1 := by
  simp only [wielandtGapWord, List.length_append, List.length_replicate, List.length_flatten,
    List.map_replicate, List.sum_replicate, List.length_cons, List.length_nil, smul_eq_mul]
  have : n - 2 + 1 = n - 1 := by omega
  rw [this]

lemma wielandt_gap_iter (n : ℕ) (hn : 3 ≤ n) (r : ℕ) :
    ∀ (d : ℕ) (hd : 1 ≤ d) (hdr : d + r < n),
      evalWord (WielandtDFA n hn) ⟨n - 1, by omega⟩
        ((List.replicate r (false :: List.replicate (n - 2) true)).flatten) = ⟨n - 1, by omega⟩ ∧
      evalWord (WielandtDFA n hn) ⟨d + r - 1, by omega⟩
        ((List.replicate r (false :: List.replicate (n - 2) true)).flatten) = ⟨d - 1, by omega⟩ := by
  induction r with
  | zero =>
    intro d _ _; simp
  | succ r ih =>
    intro d hd hdr
    rw [List.replicate_succ, List.flatten_cons, evalWord_append, evalWord_append]
    have hlast_step : evalWord (WielandtDFA n hn) ⟨n - 1, by omega⟩ (false :: List.replicate (n - 2) true) =
        ⟨n - 1, by omega⟩ := by
      rw [evalWord_cons]
      have ha : (WielandtDFA n hn).δ ⟨n - 1, by omega⟩ false = ⟨1, by omega⟩ := by
        have hnot : ¬ (n - 1 + 1 < n) := by omega
        simp [WielandtDFA, hnot]
      rw [ha]
      apply Fin.ext
      rw [wielandt_eval_b_pow]
      dsimp
      rw [show 1 + (n - 2) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hd_step : evalWord (WielandtDFA n hn) ⟨d + (r + 1) - 1, by omega⟩
        (false :: List.replicate (n - 2) true) = ⟨d + r - 1, by omega⟩ := by
      rw [evalWord_cons]
      have hlt : d + (r + 1) - 1 + 1 < n := by omega
      have ha : (WielandtDFA n hn).δ ⟨d + (r + 1) - 1, by omega⟩ false = ⟨d + r + 1, by omega⟩ := by
        apply Fin.ext
        simp only [WielandtDFA, hlt, ↓reduceDIte]
        omega
      rw [ha]
      apply Fin.ext
      rw [wielandt_eval_b_pow]
      dsimp
      have hsum : d + r + 1 + (n - 2) = n + (d + r - 1) := by omega
      rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hlast_step, hd_step]
    exact ih d hd (by omega)

theorem wielandt_pair_merge_upper (n : ℕ) (hn : 3 ≤ n) (x y : Fin n) (hxy : x ≠ y) :
    ∃ w : List Bool, w.length = unorderedPairDist n (n - 1) (uW n x) (uW n y) ∧
      evalWord (WielandtDFA n hn) x w = evalWord (WielandtDFA n hn) y w := by
  have hmerge : ∀ p q : Fin n, p ≠ q →
      let t := uW n q
      let d := if uW n p < uW n q then uW n q - uW n p else n + uW n q - uW n p
      (wielandtGapWord n t d).length = t + (d - 1) * (n - 1) + 1 ∧
      evalWord (WielandtDFA n hn) p (wielandtGapWord n t d) =
        evalWord (WielandtDFA n hn) q (wielandtGapWord n t d) := by
    intro p q hpq
    dsimp only
    set t := uW n q
    set d := if uW n p < uW n q then uW n q - uW n p else n + uW n q - uW n p
    have hup_lt := uW_lt n hn p
    have huq_lt := uW_lt n hn q
    have hune : uW n p ≠ uW n q := fun h => hpq (uW_injective n hn h)
    have hd1 : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hdn : d < n := by dsimp only [d]; split_ifs <;> omega
    refine ⟨wielandtGapWord_length n t d hn hd1, ?_⟩
    unfold wielandtGapWord
    rw [evalWord_append, evalWord_append, evalWord_append, evalWord_append]
    have hq_bt : evalWord (WielandtDFA n hn) q (List.replicate t true) = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      rw [wielandt_eval_b_pow]
      dsimp only [t, uW]
      rw [show q.val + (n - 1 - q.val) = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hp_bt : evalWord (WielandtDFA n hn) p (List.replicate t true) = ⟨d - 1, by omega⟩ := by
      apply Fin.ext
      rw [wielandt_eval_b_pow]
      have hplt := p.isLt
      have hqlt := q.isLt
      change (p.val + t) % n = d - 1
      by_cases hlt : uW n p < uW n q
      · have hd_eq : d = uW n q - uW n p := by simp only [d, hlt, ↓reduceIte]
        rw [hd_eq]
        dsimp only [t, uW] at hlt ⊢
        have hpq_gt : q.val < p.val := by omega
        have h1 : p.val + (n - 1 - q.val) = n + (p.val - q.val - 1) := by omega
        rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        omega
      · have hd_eq : d = n + uW n q - uW n p := by simp only [d, hlt, ↓reduceIte]
        rw [hd_eq]
        dsimp only [t, uW] at hlt ⊢
        have hpq_lt : p.val < q.val := by omega
        have h1 : p.val + (n - 1 - q.val) < n := by omega
        rw [Nat.mod_eq_of_lt h1]
        omega
    rw [hq_bt, hp_bt]
    have hiter := wielandt_gap_iter n hn (d - 1) 1 le_rfl (by omega)
    have h1d : (⟨1 + (d - 1) - 1, by omega⟩ : Fin n) = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1d] at hiter
    rw [hiter.1, hiter.2]
    have hnot : ¬ (n - 1 + 1 < n) := by omega
    have hlt0 : 1 - 1 + 1 < n := by omega
    simp [WielandtDFA, hnot, hlt0]
  have hune : uW n x ≠ uW n y := fun h => hxy (uW_injective n hn h)
  rcases lt_or_gt_of_ne hune with hlt | hgt
  · have hA := hmerge x y hxy
    have hB := hmerge y x hxy.symm
    simp only [hlt, ↓reduceIte, not_lt.mpr (le_of_lt hlt)] at hA hB
    unfold unorderedPairDist pairDist
    simp only [hlt, ↓reduceIte]
    by_cases hmin : uW n y + (uW n y - uW n x - 1) * (n - 1) + 1 ≤
        uW n x + (n + uW n x - uW n y - 1) * (n - 1) + 1
    · rw [min_eq_left hmin]
      exact ⟨_, hA.1, hA.2⟩
    · rw [min_eq_right (le_of_not_ge hmin)]
      exact ⟨_, hB.1, hB.2.symm⟩
  · have hA := hmerge y x hxy.symm
    have hB := hmerge x y hxy
    simp only [hgt, ↓reduceIte, not_lt.mpr (le_of_lt hgt)] at hA hB
    unfold unorderedPairDist pairDist
    simp only [not_lt.mpr (le_of_lt hgt), ↓reduceIte]
    by_cases hmin : uW n x + (uW n x - uW n y - 1) * (n - 1) + 1 ≤
        uW n y + (n + uW n y - uW n x - 1) * (n - 1) + 1
    · rw [min_eq_left hmin]
      exact ⟨_, hA.1, hA.2.symm⟩
    · rw [min_eq_right (le_of_not_ge hmin)]
      exact ⟨_, hB.1, hB.2⟩

/-- **Exact All-$(n, k)$ Compression Law on $\mathcal{W}_n$:**
    For every $n \ge 3$ and $2 \le k \le n$, every $k$-subset of $\mathcal{W}_n$ compresses in
    length $\le c_{\max}(\mathcal{W}_n, k) = q(2n - k(q + 1)) + 1$, and there exists an explicit
    $k$-subset requiring exact minimum compression length $c_{\max}(\mathcal{W}_n, k)$. -/
theorem wielandt_cmax_exact (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (∀ S : Finset (Fin n), S.card = k →
      ∃ w : List Bool, w.length ≤ cmaxWielandt n k ∧ IsCompWord (WielandtDFA n hn) S w) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ w : List Bool, IsCompWord (WielandtDFA n hn) S w → cmaxWielandt n k ≤ w.length) := by
  have hqr := cmaxWielandt_eq_qr n k (by omega) hkn
  constructor
  · intro S hScard
    let fU : Fin n → Fin n := fun x => ⟨uW n x, uW_lt n hn x⟩
    have hfU_inj : Function.Injective fU := fun a b h => uW_injective n hn (congrArg Fin.val h)
    let U : Finset (Fin n) := S.image fU
    have hUcard : U.card = k := by rw [Finset.card_image_of_injective _ hfU_inj, hScard]
    obtain ⟨ux, hux, uy, huy, hune, hle⟩ :=
      exists_pair_dist_le n (n - 1) k (by omega) (by omega) (by omega) hk hkn U hUcard
    rcases Finset.mem_image.mp hux with ⟨x, hxS, rfl⟩
    rcases Finset.mem_image.mp huy with ⟨y, hyS, rfl⟩
    have hxy : x ≠ y := fun h => hune (by subst h; rfl)
    obtain ⟨w, hwlen, hweq⟩ := wielandt_pair_merge_upper n hn x y hxy
    refine ⟨w, ?_, ?_⟩
    · rw [hwlen, hqr]; exact hle
    · rw [isCompWord_iff_exists_pair]
      exact ⟨x, hxS, y, hyS, hxy, hweq⟩
  · let invU : Fin n → Fin n := fun u => ⟨n - 1 - u.val, by omega⟩
    have hinvU : ∀ u : Fin n, uW n (invU u) = u.val := by
      intro u; unfold uW invU; dsimp; omega
    have hinvU_inj : Function.Injective invU := by
      intro a b h
      apply Fin.ext
      have := congrArg (uW n) h
      rwa [hinvU a, hinvU b] at this
    let Sopt : Finset (Fin n) := (optUSet n k hk hkn).image invU
    refine ⟨Sopt, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinvU_inj, card_optUSet]
    · intro w hw
      rw [isCompWord_iff_exists_pair] at hw
      obtain ⟨x, hx, y, hy, hxy, hweq⟩ := hw
      rcases Finset.mem_image.mp hx with ⟨ux, hux, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨uy, huy, rfl⟩
      have hune : ux ≠ uy := fun h => hxy (by subst h; rfl)
      have hlow := wielandt_pair_merge_lower n hn w _ _ hxy hweq
      rw [hinvU ux, hinvU uy] at hlow
      have hopt := optUSet_pair_dist_ge n (n - 1) k (by omega) le_rfl (by omega) hk hkn ux hux uy huy hune
      rw [hqr]
      exact le_trans hopt hlow

/-! ### Stage-Decoupled Rank-Wall Barrier -/

/-- **Rank-Wall Barrier:**
    For every $n \ge 4$, the sum of worst-case single-step compression thresholds
    $\sum_{k=2}^n c_{\max}(\mathcal{C}_n, k)$ strictly exceeds $(n - 1)^2$. Thus any argument
    that bounds $\operatorname{rt}(A)$ solely by summing one worst-case per-rank compression
    budget $c_{\max}(A, k)$ across every rank $k = 2, \dots, n$ (without coupling stages or
    certifying rank drops larger than $1$) cannot reach Černý's $(n - 1)^2$ conjecture. -/
theorem cerny_rank_wall_barrier (n : ℕ) (hn : 4 ≤ n) :
    (n - 1) ^ 2 < ∑ k ∈ Finset.Icc 2 n, cmaxCerny n k := by
  -- Every `k ∈ [2, n]` has `1 ≤ cmaxCerny n k`
  have hge1 : ∀ k ∈ Finset.Icc 2 n, 1 ≤ cmaxCerny n k := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [cmaxCerny_eq_qr n k (by omega) hk.2]
    have hq1 : 1 ≤ n / k := Nat.div_pos hk.2 (by omega)
    omega
  -- Split off `k = 2, 3, 4` and lower-bound the remaining `n - 4` terms by `1` each!
  have hsub : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc 2 n := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_Icc]
    omega
  have hsum_eq : ∑ k ∈ Finset.Icc 2 n, cmaxCerny n k =
      ∑ k ∈ ({2, 3, 4} : Finset ℕ), cmaxCerny n k +
      ∑ k ∈ Finset.Icc 2 n \ {2, 3, 4}, cmaxCerny n k := by
    rw [add_comm, Finset.sum_sdiff hsub]
  have hrest_ge : n - 4 ≤ ∑ k ∈ Finset.Icc 2 n \ {2, 3, 4}, cmaxCerny n k := by
    calc
      n - 4 = (Finset.Icc 2 n \ {2, 3, 4}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc]
        have hcard3 : ({2, 3, 4} : Finset ℕ).card = 3 := by decide
        rw [hcard3]; omega
      _ = ∑ _k ∈ Finset.Icc 2 n \ {2, 3, 4}, 1 := by simp
      _ ≤ ∑ k ∈ Finset.Icc 2 n \ {2, 3, 4}, cmaxCerny n k :=
        Finset.sum_le_sum fun k hk => hge1 k (Finset.mem_sdiff.mp hk).1
  have h234 : ∑ k ∈ ({2, 3, 4} : Finset ℕ), cmaxCerny n k =
      cmaxCerny n 2 + cmaxCerny n 3 + cmaxCerny n 4 := by
    simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
  rw [hsum_eq, h234]
  -- Now prove `(n - 1)^2 < cmaxCerny n 2 + cmaxCerny n 3 + cmaxCerny n 4 + (n - 4)` via `n % 12`!
  rw [cmaxCerny_eq_qr n 2 (by omega) (by omega),
      cmaxCerny_eq_qr n 3 (by omega) (by omega),
      cmaxCerny_eq_qr n 4 (by omega) (by omega)]
  have h2 := Nat.div_add_mod n 2
  have h3 := Nat.div_add_mod n 3
  have h4 := Nat.div_add_mod n 4
  have hm2 : n % 2 < 2 := Nat.mod_lt n (by omega)
  have hm3 : n % 3 < 3 := Nat.mod_lt n (by omega)
  have hm4 : n % 4 < 4 := Nat.mod_lt n (by omega)
  have hq2 : 1 ≤ n / 2 := Nat.div_pos (by omega) (by omega)
  have hq3 : 1 ≤ n / 3 := Nat.div_pos (by omega) (by omega)
  have hq4 : 1 ≤ n / 4 := Nat.div_pos (by omega) (by omega)
  -- Express in `ℤ`: `cmax_2 ≥ n^2/2 - n/2`, `cmax_3 ≥ n^2/3 - n`, `cmax_4 ≥ n^2/4 - n` -> sum `≥ 13/12 n^2 - ...`!
  -- Actually exact quadratic lower bounds in `ℤ` with `nlinarith` close ALL `n ≥ 4` immediately!
  have hbound : (n - 1) ^ 2 <
      ((n / 2 - 1) * n + (n / 2 + 1) * (n % 2) + n / 2) +
      ((n / 3 - 1) * n + (n / 3 + 1) * (n % 3) + n / 3) +
      ((n / 4 - 1) * n + (n / 4 + 1) * (n % 4) + n / 4) + (n - 4) := by
    by_cases hsmall : n < 24
    · interval_cases n <;> decide
    · generalize hq2e : n / 2 = q2n at h2 hq2 ⊢
      generalize hr2e : n % 2 = r2n at h2 hm2 ⊢
      generalize hq3e : n / 3 = q3n at h3 hq3 ⊢
      generalize hr3e : n % 3 = r3n at h3 hm3 ⊢
      generalize hq4e : n / 4 = q4n at h4 hq4 ⊢
      generalize hr4e : n % 4 = r4n at h4 hm4 ⊢
      zify [hq2, hq3, hq4, show 1 ≤ n by omega, show 4 ≤ n by omega]
      have h2z : 2 * (q2n : ℤ) + (r2n : ℤ) = (n : ℤ) := by exact_mod_cast h2
      have h3z : 3 * (q3n : ℤ) + (r3n : ℤ) = (n : ℤ) := by exact_mod_cast h3
      have h4z : 4 * (q4n : ℤ) + (r4n : ℤ) = (n : ℤ) := by exact_mod_cast h4
      have hm2z : (0 : ℤ) ≤ (r2n : ℤ) ∧ (r2n : ℤ) ≤ 1 := by omega
      have hm3z : (0 : ℤ) ≤ (r3n : ℤ) ∧ (r3n : ℤ) ≤ 2 := by omega
      have hm4z : (0 : ℤ) ≤ (r4n : ℤ) ∧ (r4n : ℤ) ≤ 3 := by omega
      have hnz : (24 : ℤ) ≤ (n : ℤ) := by omega
      have h2_12 : 12 * (((q2n : ℤ) - 1) * (n : ℤ) + ((q2n : ℤ) + 1) * (r2n : ℤ) + (q2n : ℤ)) =
          6 * ((n : ℤ) - (r2n : ℤ)) * ((n : ℤ) + (r2n : ℤ) + 1) - 12 * (n : ℤ) + 12 * (r2n : ℤ) := by
        linear_combination 6 * ((n : ℤ) + (r2n : ℤ) + 1) * h2z
      have h3_12 : 12 * (((q3n : ℤ) - 1) * (n : ℤ) + ((q3n : ℤ) + 1) * (r3n : ℤ) + (q3n : ℤ)) =
          4 * ((n : ℤ) - (r3n : ℤ)) * ((n : ℤ) + (r3n : ℤ) + 1) - 12 * (n : ℤ) + 12 * (r3n : ℤ) := by
        linear_combination 4 * ((n : ℤ) + (r3n : ℤ) + 1) * h3z
      have h4_12 : 12 * (((q4n : ℤ) - 1) * (n : ℤ) + ((q4n : ℤ) + 1) * (r4n : ℤ) + (q4n : ℤ)) =
          3 * ((n : ℤ) - (r4n : ℤ)) * ((n : ℤ) + (r4n : ℤ) + 1) - 12 * (n : ℤ) + 12 * (r4n : ℤ) := by
        linear_combination 3 * ((n : ℤ) + (r4n : ℤ) + 1) * h4z
      have hr2_sq : (r2n : ℤ) ^ 2 ≤ 1 := by nlinarith only [hm2z]
      have hr3_sq : (r3n : ℤ) ^ 2 ≤ 4 := by nlinarith only [hm3z]
      have hr4_sq : (r4n : ℤ) ^ 2 ≤ 9 := by nlinarith only [hm4z]
      have hquad : (0 : ℤ) < (n : ℤ) ^ 2 + 13 * (n : ℤ) - 109 := by nlinarith only [hnz]
      linarith only [h2_12, h3_12, h4_12, hm2z, hm3z, hm4z, hr2_sq, hr3_sq, hr4_sq, hquad]
  omega

end CernyAutomata
