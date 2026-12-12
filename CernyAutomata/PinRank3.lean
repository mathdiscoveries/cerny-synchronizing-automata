/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Defs
public import CernyAutomata.Basic
public import CernyAutomata.SinkFreeDFABridge
public import CernyAutomata.FranklBound
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Pure-Kernel Proof of Pin's Rank-3 Theorem (de Bondt `arXiv:1811.11660v3`) and Unconditional Pin–Frankl Bound

Proves Pin's corank-3 theorem `pin_rank3_bound` (`PinRank3Bound A`: for every synchronizing
`n`-state DFA with `n ≥ 4`, there exists a word of length at most `9` of image cardinality at
most `n - 3`) directly in pure-kernel Lean 4 (`0 sorry`, `0 native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only), following the unified proof of Michiel de Bondt
(*A short and elegant proof of a theorem of J.-E. Pin*, `arXiv:1811.11660v3`, 2022) combined with
`frankl_subset_comp_bound`:

1. If some word `w` of length `≤ 3` reaches image cardinality `≤ n - 2`, applying
   `frankl_subset_comp_bound` (`(2 + 1)(2 + 2) / 2 = 6`) extends `w` to length `≤ 9` with image
   cardinality `≤ n - 3`.
2. Otherwise every word of length `≤ 3` has image cardinality `≥ n - 1`, which forces a Pin DFA
   structure (`q₁, q₂, q₃` pairwise distinct, letters `x, y, z` with `Q·x = Q \ {q₁}`, `q₁·x = q₂·x`,
   `Q·xy = Q \ {q₂}`, `Q·xyz = Q \ {q₃}`), the Pin letter dichotomy (Lemma 2.1), and two distinct
   corank-2 images `Q \ {q₁, q₃·x}` (reached in length `4` by `xyzx`) and `Q \ {q₁, p}` (reached
   in length `5` by `w₅`, Lemma 2.3). The proof first splits on whether either corank-2 image
   admits a compressing word of length `≤ 4` (giving a length `≤ 9` word of image size `≤ n - 3`).
   In the remaining branch where neither admits a length `≤ 4` compression, Lemmas 3.1–3.3 and
   Lemma 2.2 prove that every letter simultaneously keeps the distinguished triple `C = {q₁, q₂, q₃}`
   forward-invariant (`C·s ⊆ C`) and maps its nonempty complement `Q \ C` (`|Q \ C| = n - 3 ≥ 1`
   for `n ≥ 4`) bijectively onto itself (`(Q \ C)·s = Q \ C`), forcing every word's image to
   contain both `evalWord A q₁ w ∈ C` and at least one state of `Q \ C` (`≥ 2` image states),
   contradicting synchronization.
3. Combining `frankl_subset_comp_bound` and `pin_rank3_bound` yields
   `pin_frankl_dfa_bound_unconditional`, discharging all external hypotheses from `CernyAutomata`.
-/

section PinRank3Proof

namespace CernyAutomata

private lemma exists_erase_of_card_eq_sub_one {Q : Type*} [Fintype Q] [DecidableEq Q]
    (S : Finset Q) (hn : 1 ≤ Fintype.card Q) (hcard : S.card = Fintype.card Q - 1) :
    ∃ q : Q, S = Finset.univ.erase q := by
  have hc : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
    omega
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hc
  refine ⟨q, ?_⟩
  ext x
  have hmem : x ∈ Finset.univ \ S ↔ x = q := by
    rw [hq, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hmem
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  tauto

private lemma card_univ_erase {Q : Type*} [Fintype Q] [DecidableEq Q] (q : Q) :
    (Finset.univ.erase q).card = Fintype.card Q - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]

private lemma card_univ_erase_pair {Q : Type*} [Fintype Q] [DecidableEq Q]
    {a b : Q} (hab : a ≠ b) :
    ((Finset.univ.erase a).erase b).card = Fintype.card Q - 2 := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [Finset.card_erase_of_mem hb, card_univ_erase]
  omega

private lemma bijective_of_imgSet_univ_eq {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (w : List α) (h : imgSet A w Finset.univ = Finset.univ) :
    Function.Bijective (fun q => evalWord A q w) := by
  have hcard : (imgSet A w Finset.univ).card = Finset.univ.card := congrArg Finset.card h
  have hinjOn : Set.InjOn (fun q => evalWord A q w) (Finset.univ : Finset Q) :=
    Finset.injOn_of_card_image_eq hcard
  have hinj : Function.Injective (fun q => evalWord A q w) := fun x y hxy =>
    hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  exact Finite.injective_iff_bijective.mp hinj

private lemma imgSet_erase_of_injOn {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (w : List α) (S : Finset Q) (a : Q)
    (hinj : Set.InjOn (fun q => evalWord A q w) S) (ha : a ∈ S) :
    imgSet A w (S.erase a) = (imgSet A w S).erase (evalWord A a w) := by
  ext y
  simp only [mem_imgSet, Finset.mem_erase]
  constructor
  · rintro ⟨x, ⟨hxa, hxS⟩, rfl⟩
    exact ⟨fun heq => hxa (hinj hxS ha heq), x, hxS, rfl⟩
  · rintro ⟨hyne, x, hxS, rfl⟩
    exact ⟨x, ⟨fun hxa => hyne (by rw [hxa]), hxS⟩, rfl⟩

private lemma imgSet_sdiff_of_injOn {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (w : List α) (S T : Finset Q)
    (hinj : Set.InjOn (fun q => evalWord A q w) S) (hTS : T ⊆ S) :
    imgSet A w (S \ T) = imgSet A w S \ imgSet A w T := by
  ext y
  simp only [mem_imgSet, Finset.mem_sdiff]
  constructor
  · rintro ⟨x, ⟨hxS, hxT⟩, rfl⟩
    refine ⟨⟨x, hxS, rfl⟩, ?_⟩
    rintro ⟨t, htT, hteq⟩
    exact hxT (hinj (hTS htT) hxS hteq ▸ htT)
  · rintro ⟨⟨x, hxS, rfl⟩, hnot⟩
    refine ⟨x, ⟨hxS, fun hxT => hnot ⟨x, hxT, rfl⟩⟩, rfl⟩

private lemma imgSet_pair {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (w : List α) (a b : Q) :
    imgSet A w {a, b} = {evalWord A a w, evalWord A b w} := by
  ext y
  simp [mem_imgSet, eq_comm]

private lemma card_imgSet_lt_of_pair_merge {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (S : Finset Q) (w : List α) {a b : Q}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (heq : evalWord A a w = evalWord A b w) :
    (imgSet A w S).card < S.card :=
  (isCompWord_iff_exists_pair A S w).mpr ⟨a, ha, b, hb, hab, heq⟩

private structure PinData {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) where
  hn : 4 ≤ Fintype.card Q
  hno3 : ∀ w : List α, w.length ≤ 3 → Fintype.card Q - 1 ≤ (imgSet A w Finset.univ).card
  q1 : Q
  q2 : Q
  q3 : Q
  h12 : q1 ≠ q2
  h13 : q1 ≠ q3
  h23 : q2 ≠ q3
  x : α
  y : α
  z : α
  hQx : imgSet A [x] Finset.univ = Finset.univ.erase q1
  h12x : A.δ q1 x = A.δ q2 x
  hQxy : imgSet A [x, y] Finset.univ = Finset.univ.erase q2
  hQxyz : imgSet A [x, y, z] Finset.univ = Finset.univ.erase q3

private lemma pin_imgSet_x_erase_q1 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    imgSet A [P.x] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 := by
  have hsub : imgSet A [P.x] (Finset.univ.erase P.q1) ⊆ Finset.univ.erase P.q1 := by
    rw [← P.hQx]
    exact imgSet_mono A [P.x] (Finset.subset_univ _)
  have hge : Fintype.card Q - 1 ≤ (imgSet A [P.x] (Finset.univ.erase P.q1)).card := by
    have h := P.hno3 [P.x, P.x] (by simp)
    have heq : imgSet A [P.x, P.x] Finset.univ = imgSet A [P.x] (Finset.univ.erase P.q1) := by
      rw [← P.hQx, ← imgSet_append]
      rfl
    rwa [heq] at h
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_univ_erase]; omega)

private lemma pin_x_injOn {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    Set.InjOn (fun q => evalWord A q [P.x]) (Finset.univ.erase P.q1) := by
  apply Finset.injOn_of_card_image_eq
  change (imgSet A [P.x] (Finset.univ.erase P.q1)).card = (Finset.univ.erase P.q1).card
  rw [pin_imgSet_x_erase_q1 P]

private lemma pin_imgSet_x_erase_of_ne {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) {r : Q} (hr1 : r ≠ P.q1) (hr2 : r ≠ P.q2) :
    imgSet A [P.x] (Finset.univ.erase r) = (Finset.univ.erase P.q1).erase (A.δ r P.x) ∧
      A.δ r P.x ≠ P.q1 := by
  have hr_mem : r ∈ Finset.univ.erase P.q1 := Finset.mem_erase.mpr ⟨hr1, Finset.mem_univ r⟩
  have hrx_mem : A.δ r P.x ∈ Finset.univ.erase P.q1 := by
    rw [← pin_imgSet_x_erase_q1 P]
    exact mem_imgSet.mpr ⟨r, hr_mem, rfl⟩
  have hrx_ne1 : A.δ r P.x ≠ P.q1 := (Finset.mem_erase.mp hrx_mem).1
  refine ⟨?_, hrx_ne1⟩
  ext v
  simp only [mem_imgSet, Finset.mem_erase, Finset.mem_univ, and_true, evalWord_singleton]
  constructor
  · rintro ⟨u, hur, rfl⟩
    have hu_mem : A.δ u P.x ∈ Finset.univ.erase P.q1 := by
      rw [← P.hQx]
      exact mem_imgSet.mpr ⟨u, Finset.mem_univ u, rfl⟩
    refine ⟨?_, (Finset.mem_erase.mp hu_mem).1⟩
    intro heq
    by_cases hu1 : u = P.q1
    · subst hu1
      have hq2_mem : P.q2 ∈ Finset.univ.erase P.q1 :=
        Finset.mem_erase.mpr ⟨P.h12.symm, Finset.mem_univ P.q2⟩
      have h2r : P.q2 = r := pin_x_injOn P hq2_mem hr_mem (P.h12x.symm.trans heq)
      exact hr2 h2r.symm
    · have hu_mem' : u ∈ Finset.univ.erase P.q1 := Finset.mem_erase.mpr ⟨hu1, Finset.mem_univ u⟩
      exact hur (pin_x_injOn P hu_mem' hr_mem heq)
  · rintro ⟨hvrx, hv1⟩
    have hv_mem : v ∈ imgSet A [P.x] (Finset.univ.erase P.q1) := by
      rw [pin_imgSet_x_erase_q1 P]
      exact Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v⟩
    obtain ⟨u, hu, huv⟩ := mem_imgSet.mp hv_mem
    refine ⟨u, fun hur => hvrx (by rw [← huv, hur]; rfl), huv⟩

private lemma pin_imgSet_xyzx {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    imgSet A [P.x, P.y, P.z, P.x] Finset.univ =
      (Finset.univ.erase P.q1).erase (A.δ P.q3 P.x) ∧ A.δ P.q3 P.x ≠ P.q1 := by
  have heq : imgSet A [P.x, P.y, P.z, P.x] Finset.univ =
      imgSet A [P.x] (Finset.univ.erase P.q3) := by
    rw [← P.hQxyz, ← imgSet_append]
    rfl
  rw [heq]
  exact pin_imgSet_x_erase_of_ne P P.h13.symm P.h23.symm

/-- Build `PinData A` whenever `n ≥ 4`, `A` is synchronizing, and no word of length `≤ 3`
reaches image cardinality `≤ n - 2`. -/
private lemma build_pinData {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 4 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hno3 : ∀ w : List α, w.length ≤ 3 → Fintype.card Q - 1 ≤ (imgSet A w Finset.univ).card) :
    Nonempty (PinData A) := by
  obtain ⟨ws, hws⟩ := hsync
  unfold IsSyncWord at hws
  -- Step 1: find letter `x` with `imgSet A [x] univ ≠ univ`
  have hex_x : ∃ x : α, imgSet A [x] Finset.univ ≠ Finset.univ := by
    by_contra hall
    push Not at hall
    have hfix : ∀ u : List α, imgSet A u Finset.univ = Finset.univ := by
      intro u
      induction u with
      | nil => exact imgSet_nil A Finset.univ
      | cons a t ih => rw [imgSet_cons, hall a, ih]
    have hc := congrArg Finset.card (hfix ws)
    rw [hws, Finset.card_univ] at hc
    omega
  obtain ⟨x, hx⟩ := hex_x
  have hx_lt : (imgSet A [x] Finset.univ).card < Fintype.card Q := by
    have hle : (imgSet A [x] Finset.univ).card ≤ Fintype.card Q := Finset.card_le_univ _
    have hne : (imgSet A [x] Finset.univ).card ≠ Fintype.card Q := fun heq =>
      hx (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega))
    omega
  have hx_eq : (imgSet A [x] Finset.univ).card = Fintype.card Q - 1 := by
    have hge := hno3 [x] (by simp)
    omega
  obtain ⟨q1, hQx⟩ := exists_erase_of_card_eq_sub_one (imgSet A [x] Finset.univ) (by omega) hx_eq
  have hcomp_x : IsCompWord A Finset.univ [x] := by
    unfold IsCompWord
    rw [Finset.card_univ]
    exact hx_lt
  obtain ⟨a, _, b, _, hab, habx⟩ := (isCompWord_iff_exists_pair A Finset.univ [x]).mp hcomp_x
  have hxx_no : ¬ (a ≠ q1 ∧ b ≠ q1) := by
    rintro ⟨ha1, hb1⟩
    have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase q1) [x]
      (Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a⟩)
      (Finset.mem_erase.mpr ⟨hb1, Finset.mem_univ b⟩) hab habx
    have hge := hno3 [x, x] (by simp)
    have hcomp2 : imgSet A [x, x] Finset.univ = imgSet A [x] (Finset.univ.erase q1) := by
      rw [← hQx, ← imgSet_append]
      rfl
    rw [hcomp2] at hge
    rw [card_univ_erase] at hlt
    omega
  obtain ⟨q2, h12, h12x⟩ : ∃ q2 : Q, q1 ≠ q2 ∧ A.δ q1 x = A.δ q2 x := by
    by_cases ha1 : a = q1
    · subst ha1
      exact ⟨b, hab, habx⟩
    · have hb1 : b = q1 := by tauto
      subst hb1
      exact ⟨a, hab.symm, habx.symm⟩
  -- Step 2: find letter `y` moving `univ.erase q1`
  have hex_y : ∃ y : α, imgSet A [y] (Finset.univ.erase q1) ≠ Finset.univ.erase q1 := by
    by_contra hall
    push Not at hall
    have hfix : ∀ u : List α, imgSet A u (Finset.univ.erase q1) = Finset.univ.erase q1 := by
      intro u
      induction u with
      | nil => exact imgSet_nil A _
      | cons c t ih => rw [imgSet_cons, hall c, ih]
    have hle := Finset.card_le_card (imgSet_mono A ws (Finset.subset_univ (Finset.univ.erase q1)))
    rw [hfix ws, hws, card_univ_erase] at hle
    omega
  obtain ⟨y, hy⟩ := hex_y
  have hxy_card : (imgSet A [x, y] Finset.univ).card = Fintype.card Q - 1 := by
    have hge := hno3 [x, y] (by simp)
    have hle : (imgSet A [x, y] Finset.univ).card ≤ Fintype.card Q - 1 := by
      have heq : imgSet A [x, y] Finset.univ = imgSet A [y] (Finset.univ.erase q1) := by
        rw [← hQx, ← imgSet_append]; rfl
      rw [heq]
      exact le_trans (card_imgSet_le A [y] _) (le_of_eq (card_univ_erase q1))
    omega
  obtain ⟨r, hQxy_r⟩ := exists_erase_of_card_eq_sub_one (imgSet A [x, y] Finset.univ) (by omega) hxy_card
  have hr1 : r ≠ q1 := by
    intro hr
    rw [hr] at hQxy_r
    have heq : imgSet A [x, y] Finset.univ = imgSet A [y] (Finset.univ.erase q1) := by
      rw [← hQx, ← imgSet_append]; rfl
    exact hy (heq.symm.trans hQxy_r)
  have hr2 : r = q2 := by
    by_contra hne
    have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase r) [x]
      (Finset.mem_erase.mpr ⟨hr1.symm, Finset.mem_univ q1⟩)
      (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ q2⟩) h12 h12x
    have hge := hno3 [x, y, x] (by simp)
    have heq : imgSet A [x, y, x] Finset.univ = imgSet A [x] (Finset.univ.erase r) := by
      rw [← hQxy_r, ← imgSet_append]; rfl
    rw [heq] at hge
    rw [card_univ_erase] at hlt
    omega
  rw [hr2] at hQxy_r
  -- Every letter maps `univ.erase q1` into `{univ.erase q1, univ.erase q2}`
  have hq1_closed : ∀ s : α,
      imgSet A [s] (Finset.univ.erase q1) = Finset.univ.erase q1 ∨
      imgSet A [s] (Finset.univ.erase q1) = Finset.univ.erase q2 := by
    intro s
    have hcard_xs : (imgSet A [x, s] Finset.univ).card = Fintype.card Q - 1 := by
      have hge := hno3 [x, s] (by simp)
      have heq : imgSet A [x, s] Finset.univ = imgSet A [s] (Finset.univ.erase q1) := by
        rw [← hQx, ← imgSet_append]; rfl
      have hle := le_trans (card_imgSet_le A [s] (Finset.univ.erase q1)) (le_of_eq (card_univ_erase q1))
      rw [heq] at hge ⊢
      omega
    obtain ⟨r', hQxs⟩ := exists_erase_of_card_eq_sub_one (imgSet A [x, s] Finset.univ) (by omega) hcard_xs
    have heq : imgSet A [x, s] Finset.univ = imgSet A [s] (Finset.univ.erase q1) := by
      rw [← hQx, ← imgSet_append]; rfl
    by_cases h1 : r' = q1
    · left; rw [← heq, hQxs, h1]
    · by_cases h2 : r' = q2
      · right; rw [← heq, hQxs, h2]
      · exfalso
        have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase r') [x]
          (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ q1⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm h2, Finset.mem_univ q2⟩) h12 h12x
        have hge := hno3 [x, s, x] (by simp)
        have h3 : imgSet A [x, s, x] Finset.univ = imgSet A [x] (Finset.univ.erase r') := by
          rw [← hQxs, ← imgSet_append]; rfl
        rw [h3] at hge
        rw [card_univ_erase] at hlt
        omega
  -- Step 3: find letter `z` mapping `univ.erase q2` outside `{univ.erase q1, univ.erase q2}`
  have hex_z : ∃ z : α,
      imgSet A [z] (Finset.univ.erase q2) ≠ Finset.univ.erase q1 ∧
      imgSet A [z] (Finset.univ.erase q2) ≠ Finset.univ.erase q2 := by
    by_contra hall
    push Not at hall
    have hclosed : ∀ u : List α,
        imgSet A u (Finset.univ.erase q1) = Finset.univ.erase q1 ∨
        imgSet A u (Finset.univ.erase q1) = Finset.univ.erase q2 := by
      intro u
      induction u with
      | nil => left; exact imgSet_nil A _
      | cons c t ih =>
        -- Actually induct from the right via `List.reverseRecOn`
        revert ih
        exact fun _ => by
          -- Do clean induction on `u` with generalized starting set
          have hgen : ∀ (v : List α) (S : Finset Q),
              (S = Finset.univ.erase q1 ∨ S = Finset.univ.erase q2) →
              imgSet A v S = Finset.univ.erase q1 ∨ imgSet A v S = Finset.univ.erase q2 := by
            intro v
            induction v with
            | nil => intro S hS; simpa [imgSet_nil] using hS
            | cons a rest ihv =>
              intro S hS
              rw [imgSet_cons]
              apply ihv
              rcases hS with rfl | rfl
              · exact hq1_closed a
              · by_cases ha1 : imgSet A [a] (Finset.univ.erase q2) = Finset.univ.erase q1
                · exact Or.inl ha1
                · exact Or.inr (hall a ha1)
          exact hgen (c :: t) (Finset.univ.erase q1) (Or.inl rfl)
    have hle := Finset.card_le_card (imgSet_mono A ws (Finset.subset_univ (Finset.univ.erase q1)))
    rcases hclosed ws with h1 | h2
    · rw [h1, hws, card_univ_erase] at hle; omega
    · rw [h2, hws, card_univ_erase] at hle; omega
  obtain ⟨z, hz1, hz2⟩ := hex_z
  have hxyz_card : (imgSet A [x, y, z] Finset.univ).card = Fintype.card Q - 1 := by
    have hge := hno3 [x, y, z] (by simp)
    have heq : imgSet A [x, y, z] Finset.univ = imgSet A [z] (Finset.univ.erase q2) := by
      rw [← hQxy_r, ← imgSet_append]; rfl
    have hle := le_trans (card_imgSet_le A [z] (Finset.univ.erase q2)) (le_of_eq (card_univ_erase q2))
    rw [heq] at hge ⊢
    omega
  obtain ⟨q3, hQxyz⟩ := exists_erase_of_card_eq_sub_one (imgSet A [x, y, z] Finset.univ) (by omega) hxyz_card
  have h13 : q1 ≠ q3 := by
    intro h
    subst h
    have heq : imgSet A [x, y, z] Finset.univ = imgSet A [z] (Finset.univ.erase q2) := by
      rw [← hQxy_r, ← imgSet_append]; rfl
    exact hz1 (heq.symm.trans hQxyz)
  have h23 : q2 ≠ q3 := by
    intro h
    subst h
    have heq : imgSet A [x, y, z] Finset.univ = imgSet A [z] (Finset.univ.erase q2) := by
      rw [← hQxy_r, ← imgSet_append]; rfl
    exact hz2 (heq.symm.trans hQxyz)
  exact ⟨{ hn, hno3, q1, q2, q3, h12, h13, h23, x, y, z, hQx, h12x, hQxy := hQxy_r, hQxyz }⟩

/-- Lemma 2.1 (J.-E. Pin): every letter `s` in a Pin DFA either acts bijectively on `Q`
with `q₁·s ∈ {q₁, q₂}`, or maps `Q`, `Q \ {q₁}`, and `Q \ {q₂}` all onto `Q \ {q₁}` with
`q₁·s = q₂·s`. -/
private lemma pin_lemma_2_1 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) (s : α) :
    (Function.Bijective (fun q => A.δ q s) ∧ (A.δ P.q1 s = P.q1 ∨ A.δ P.q1 s = P.q2)) ∨
    (imgSet A [s] Finset.univ = Finset.univ.erase P.q1 ∧
      imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 ∧
      imgSet A [s] (Finset.univ.erase P.q2) = Finset.univ.erase P.q1 ∧
      A.δ P.q1 s = A.δ P.q2 s) := by
  by_cases hfull : imgSet A [s] Finset.univ = Finset.univ
  · left
    have hbij : Function.Bijective (fun q => A.δ q s) := bijective_of_imgSet_univ_eq A [s] hfull
    refine ⟨hbij, ?_⟩
    have hQxs : imgSet A [P.x, s] Finset.univ = Finset.univ.erase (A.δ P.q1 s) := by
      have heq : imgSet A [P.x, s] Finset.univ = imgSet A [s] (Finset.univ.erase P.q1) := by
        rw [← P.hQx, ← imgSet_append]; rfl
      rw [heq, imgSet_erase_of_injOn A [s] Finset.univ P.q1
        (fun a _ b _ h => hbij.1 h) (Finset.mem_univ P.q1), hfull]
      rfl
    by_contra hnot
    push Not at hnot
    have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase (A.δ P.q1 s)) [P.x]
      (Finset.mem_erase.mpr ⟨Ne.symm hnot.1, Finset.mem_univ P.q1⟩)
      (Finset.mem_erase.mpr ⟨Ne.symm hnot.2, Finset.mem_univ P.q2⟩) P.h12 P.h12x
    have hge := P.hno3 [P.x, s, P.x] (by simp)
    have h3 : imgSet A [P.x, s, P.x] Finset.univ = imgSet A [P.x] (Finset.univ.erase (A.δ P.q1 s)) := by
      rw [← hQxs, ← imgSet_append]; rfl
    rw [h3] at hge
    rw [card_univ_erase] at hlt
    omega
  · right
    have hs_lt : (imgSet A [s] Finset.univ).card < Fintype.card Q := by
      have hle : (imgSet A [s] Finset.univ).card ≤ Fintype.card Q := Finset.card_le_univ _
      have hne : (imgSet A [s] Finset.univ).card ≠ Fintype.card Q := fun heq =>
        hfull (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; omega))
      omega
    have hs_card : (imgSet A [s] Finset.univ).card = Fintype.card Q - 1 := by
      have hge := P.hno3 [s] (by simp)
      omega
    obtain ⟨r, hQs⟩ := exists_erase_of_card_eq_sub_one (imgSet A [s] Finset.univ) (by omega) hs_card
    have hr1 : r = P.q1 := by
      by_contra hne1
      by_cases hne2 : r = P.q2
      · subst hne2
        have hszx : imgSet A [s, P.z, P.x] Finset.univ = imgSet A [P.x, P.y, P.z, P.x] Finset.univ := by
          have h1 : imgSet A [s, P.z, P.x] Finset.univ = imgSet A [P.z, P.x] (Finset.univ.erase P.q2) := by
            rw [← hQs, ← imgSet_append]; rfl
          have h2 : imgSet A [P.x, P.y, P.z, P.x] Finset.univ =
              imgSet A [P.z, P.x] (Finset.univ.erase P.q2) := by
            rw [← P.hQxy, ← imgSet_append]; rfl
          rw [h1, h2]
        have hge := P.hno3 [s, P.z, P.x] (by simp)
        obtain ⟨hxyzx, hq3x_ne1⟩ := pin_imgSet_xyzx P
        rw [hszx, hxyzx, card_univ_erase_pair hq3x_ne1.symm] at hge
        have := P.hn
        omega
      · have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase r) [P.x]
          (Finset.mem_erase.mpr ⟨Ne.symm hne1, Finset.mem_univ P.q1⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hne2, Finset.mem_univ P.q2⟩) P.h12 P.h12x
        have hge := P.hno3 [s, P.x] (by simp)
        have h2 : imgSet A [s, P.x] Finset.univ = imgSet A [P.x] (Finset.univ.erase r) := by
          rw [← hQs, ← imgSet_append]; rfl
        rw [h2] at hge
        rw [card_univ_erase] at hlt
        omega
    subst hr1
    have hq1_eq : imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 := by
      have hsub : imgSet A [s] (Finset.univ.erase P.q1) ⊆ Finset.univ.erase P.q1 := by
        rw [← hQs]; exact imgSet_mono A [s] (Finset.subset_univ _)
      have hge := P.hno3 [P.x, s] (by simp)
      have heq : imgSet A [P.x, s] Finset.univ = imgSet A [s] (Finset.univ.erase P.q1) := by
        rw [← P.hQx, ← imgSet_append]; rfl
      rw [heq] at hge
      exact Finset.eq_of_subset_of_card_le hsub (by rw [card_univ_erase]; omega)
    have hq2_eq : imgSet A [s] (Finset.univ.erase P.q2) = Finset.univ.erase P.q1 := by
      have hsub : imgSet A [s] (Finset.univ.erase P.q2) ⊆ Finset.univ.erase P.q1 := by
        rw [← hQs]; exact imgSet_mono A [s] (Finset.subset_univ _)
      have hge := P.hno3 [P.x, P.y, s] (by simp)
      have heq : imgSet A [P.x, P.y, s] Finset.univ = imgSet A [s] (Finset.univ.erase P.q2) := by
        rw [← P.hQxy, ← imgSet_append]; rfl
      rw [heq] at hge
      exact Finset.eq_of_subset_of_card_le hsub (by rw [card_univ_erase]; omega)
    have h12s : A.δ P.q1 s = A.δ P.q2 s := by
      have hq1s_mem : A.δ P.q1 s ∈ imgSet A [s] (Finset.univ.erase P.q1) := by
        rw [hq1_eq, ← hQs]
        exact mem_imgSet.mpr ⟨P.q1, Finset.mem_univ P.q1, rfl⟩
      obtain ⟨u, hu, hus⟩ := mem_imgSet.mp hq1s_mem
      have hu1 : u ≠ P.q1 := (Finset.mem_erase.mp hu).1
      by_cases hu2 : u = P.q2
      · subst hu2; exact hus.symm
      · exfalso
        have hlt := card_imgSet_lt_of_pair_merge A (Finset.univ.erase P.q2) [s]
          (Finset.mem_erase.mpr ⟨P.h12, Finset.mem_univ P.q1⟩)
          (Finset.mem_erase.mpr ⟨hu2, Finset.mem_univ u⟩) hu1.symm hus.symm
        rw [hq2_eq, card_univ_erase, card_univ_erase] at hlt
        omega
    exact ⟨hQs, hq1_eq, hq2_eq, h12s⟩

private lemma pin_y_props {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    Function.Bijective (fun q => A.δ q P.y) ∧ A.δ P.q1 P.y = P.q2 := by
  have h1in : P.q1 ∈ imgSet A [P.y] Finset.univ := by
    have hsub : imgSet A [P.x, P.y] Finset.univ ⊆ imgSet A [P.y] Finset.univ := by
      have heq : imgSet A [P.x, P.y] Finset.univ = imgSet A [P.y] (imgSet A [P.x] Finset.univ) := by
        rw [← imgSet_append]; rfl
      rw [heq]; exact imgSet_mono A [P.y] (Finset.subset_univ _)
    rw [P.hQxy] at hsub
    exact hsub (Finset.mem_erase.mpr ⟨P.h12, Finset.mem_univ P.q1⟩)
  rcases pin_lemma_2_1 P P.y with ⟨hbij, h1y⟩ | ⟨hQy, _, _, _⟩
  · refine ⟨hbij, ?_⟩
    rcases h1y with h11 | h12
    · exfalso
      have heq : imgSet A [P.x, P.y] Finset.univ = Finset.univ.erase P.q1 := by
        have h1 : imgSet A [P.x, P.y] Finset.univ = imgSet A [P.y] (Finset.univ.erase P.q1) := by
          rw [← P.hQx, ← imgSet_append]; rfl
        have hfull : imgSet A [P.y] Finset.univ = Finset.univ := by
          ext v; simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]
          exact hbij.2 v
        rw [h1, imgSet_erase_of_injOn A [P.y] Finset.univ P.q1
          (fun a _ b _ h => hbij.1 h) (Finset.mem_univ P.q1), hfull]
        simpa [evalWord_singleton] using congrArg Finset.univ.erase h11
      have h2 := P.hQxy.symm.trans heq
      have : P.q2 ∈ Finset.univ.erase P.q2 := by
        rw [h2]; exact Finset.mem_erase.mpr ⟨P.h12.symm, Finset.mem_univ P.q2⟩
      exact (Finset.mem_erase.mp this).1 rfl
    · exact h12
  · exfalso
    rw [hQy] at h1in
    exact (Finset.mem_erase.mp h1in).1 rfl

private lemma pin_z_props {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    Function.Bijective (fun q => A.δ q P.z) ∧ A.δ P.q2 P.z = P.q3 ∧
      (A.δ P.q1 P.z = P.q1 ∨ A.δ P.q1 P.z = P.q2) := by
  have h1in : P.q1 ∈ imgSet A [P.z] Finset.univ := by
    have hsub : imgSet A [P.x, P.y, P.z] Finset.univ ⊆ imgSet A [P.z] Finset.univ := by
      have heq : imgSet A [P.x, P.y, P.z] Finset.univ =
          imgSet A [P.z] (imgSet A [P.x, P.y] Finset.univ) := by
        rw [← imgSet_append]; rfl
      rw [heq]; exact imgSet_mono A [P.z] (Finset.subset_univ _)
    rw [P.hQxyz] at hsub
    exact hsub (Finset.mem_erase.mpr ⟨P.h13, Finset.mem_univ P.q1⟩)
  rcases pin_lemma_2_1 P P.z with ⟨hbij, h1z⟩ | ⟨hQz, _, _, _⟩
  · refine ⟨hbij, ?_, h1z⟩
    have hfull : imgSet A [P.z] Finset.univ = Finset.univ := by
      ext v; simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]; exact hbij.2 v
    have hQxyz' : imgSet A [P.x, P.y, P.z] Finset.univ = Finset.univ.erase (A.δ P.q2 P.z) := by
      have h1 : imgSet A [P.x, P.y, P.z] Finset.univ = imgSet A [P.z] (Finset.univ.erase P.q2) := by
        rw [← P.hQxy, ← imgSet_append]; rfl
      rw [h1, imgSet_erase_of_injOn A [P.z] Finset.univ P.q2
        (fun a _ b _ h => hbij.1 h) (Finset.mem_univ P.q2), hfull]
      rfl
    have heq : Finset.univ.erase (A.δ P.q2 P.z) = Finset.univ.erase P.q3 :=
      hQxyz'.symm.trans P.hQxyz
    by_contra hne
    have : A.δ P.q2 P.z ∈ Finset.univ.erase (A.δ P.q2 P.z) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    exact (Finset.mem_erase.mp this).1 rfl
  · exfalso
    rw [hQz] at h1in
    exact (Finset.mem_erase.mp h1in).1 rfl

/-- Lemma 2.3 (de Bondt): in any Pin DFA, there exists `p ∉ {q₁, q₃·x}` and a word `w` of
length `5` reaching `Q \ {q₁, p}`. -/
private lemma pin_lemma_2_3 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) :
    ∃ p : Q, p ≠ P.q1 ∧ p ≠ A.δ P.q3 P.x ∧
      ∃ w : List α, w.length = 5 ∧ imgSet A w Finset.univ = (Finset.univ.erase P.q1).erase p := by
  obtain ⟨hxyzx, hq3x_ne1⟩ := pin_imgSet_xyzx P
  have hq3x_mem : A.δ P.q3 P.x ∈ Finset.univ.erase P.q1 :=
    Finset.mem_erase.mpr ⟨hq3x_ne1, Finset.mem_univ _⟩
  by_cases hxx : A.δ (A.δ P.q3 P.x) P.x ≠ A.δ P.q3 P.x
  · refine ⟨A.δ (A.δ P.q3 P.x) P.x, ?_, hxx, [P.x, P.y, P.z, P.x, P.x], rfl, ?_⟩
    · have hm : A.δ (A.δ P.q3 P.x) P.x ∈ Finset.univ.erase P.q1 := by
        rw [← pin_imgSet_x_erase_q1 P]
        exact mem_imgSet.mpr ⟨A.δ P.q3 P.x, hq3x_mem, rfl⟩
      exact (Finset.mem_erase.mp hm).1
    · have hstep : imgSet A [P.x, P.y, P.z, P.x, P.x] Finset.univ =
          imgSet A [P.x] ((Finset.univ.erase P.q1).erase (A.δ P.q3 P.x)) := by
        rw [← hxyzx, ← imgSet_append]; rfl
      rw [hstep, imgSet_erase_of_injOn A [P.x] (Finset.univ.erase P.q1) (A.δ P.q3 P.x)
        (pin_x_injOn P) hq3x_mem, pin_imgSet_x_erase_q1 P]
      rfl
  · push Not at hxx
    have hq3x_eq : A.δ P.q3 P.x = P.q3 :=
      pin_x_injOn P hq3x_mem (Finset.mem_erase.mpr ⟨P.h13.symm, Finset.mem_univ P.q3⟩) hxx
    obtain ⟨hz_bij, h2z, h1z_cases⟩ := pin_z_props P
    have hz_full : imgSet A [P.z] Finset.univ = Finset.univ := by
      ext v; simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]; exact hz_bij.2 v
    have hz_erase2 : ∀ a b : Q,
        imgSet A [P.z] ((Finset.univ.erase a).erase b) =
          (Finset.univ.erase (A.δ a P.z)).erase (A.δ b P.z) := by
      intro a b
      by_cases hab : b = a
      · rw [hab, Finset.erase_idem, Finset.erase_idem, imgSet_erase_of_injOn A [P.z] Finset.univ a
          (fun u _ v _ h => hz_bij.1 h) (Finset.mem_univ a), hz_full]
        rfl
      · rw [imgSet_erase_of_injOn A [P.z] (Finset.univ.erase a) b
          (fun u _ v _ h => hz_bij.1 h) (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ b⟩),
          imgSet_erase_of_injOn A [P.z] Finset.univ a
          (fun u _ v _ h => hz_bij.1 h) (Finset.mem_univ a), hz_full]
        rfl
    by_cases h13z : A.δ P.q1 P.z = P.q1 ∨ A.δ P.q3 P.z = P.q1
    · rcases h13z with h1z | h3z
      · refine ⟨A.δ P.q3 P.z, fun h => P.h13 (hz_bij.1 (h1z.trans h.symm)),
          fun h => P.h23 (hz_bij.1 (h2z.trans (hq3x_eq.symm.trans h.symm))),
          [P.x, P.y, P.z, P.x, P.z], rfl, ?_⟩
        have hstep : imgSet A [P.x, P.y, P.z, P.x, P.z] Finset.univ =
            imgSet A [P.z] ((Finset.univ.erase P.q1).erase P.q3) := by
          rw [← hq3x_eq, ← hxyzx, ← imgSet_append]; rfl
        rw [hstep, hz_erase2, h1z]
      · refine ⟨A.δ P.q1 P.z, fun h => P.h13 (hz_bij.1 (h.trans h3z.symm)),
          fun h => P.h12 (hz_bij.1 (h.trans (hq3x_eq.trans h2z.symm))),
          [P.x, P.y, P.z, P.x, P.z], rfl, ?_⟩
        have hstep : imgSet A [P.x, P.y, P.z, P.x, P.z] Finset.univ =
            imgSet A [P.z] ((Finset.univ.erase P.q1).erase P.q3) := by
          rw [← hq3x_eq, ← hxyzx, ← imgSet_append]; rfl
        rw [hstep, hz_erase2, h3z, Finset.erase_right_comm]
    · push Not at h13z
      have h1z2 : A.δ P.q1 P.z = P.q2 := by
        rcases h1z_cases with h11 | h12
        · exact absurd h11 h13z.1
        · exact h12
      let q4 : Q := A.δ P.q3 P.z
      have hq4_ne1 : q4 ≠ P.q1 := h13z.2
      have hq4_ne2 : q4 ≠ P.q2 := fun h => P.h13 (hz_bij.1 (h1z2.trans h.symm))
      have hq4_ne3 : q4 ≠ P.q3 := fun h => P.h23 (hz_bij.1 (h2z.trans h.symm))
      obtain ⟨hq4x_img, hq4x_ne1⟩ := pin_imgSet_x_erase_of_ne P hq4_ne1 hq4_ne2
      have hq4x_ne3x : A.δ q4 P.x ≠ A.δ P.q3 P.x := fun h =>
        hq4_ne3 (pin_x_injOn P (Finset.mem_erase.mpr ⟨hq4_ne1, Finset.mem_univ q4⟩)
          (Finset.mem_erase.mpr ⟨P.h13.symm, Finset.mem_univ P.q3⟩) h)
      refine ⟨A.δ q4 P.x, hq4x_ne1, hq4x_ne3x, [P.x, P.y, P.z, P.z, P.x], rfl, ?_⟩
      have hxyzz : imgSet A [P.x, P.y, P.z, P.z] Finset.univ = Finset.univ.erase q4 := by
        have h1 : imgSet A [P.x, P.y, P.z, P.z] Finset.univ =
            imgSet A [P.z] (Finset.univ.erase P.q3) := by
          rw [← P.hQxyz, ← imgSet_append]; rfl
        rw [h1, imgSet_erase_of_injOn A [P.z] Finset.univ P.q3
          (fun u _ v _ h => hz_bij.1 h) (Finset.mem_univ P.q3), hz_full]
        rfl
      have hstep : imgSet A [P.x, P.y, P.z, P.z, P.x] Finset.univ =
          imgSet A [P.x] (Finset.univ.erase q4) := by
        rw [← hxyzz, ← imgSet_append]; rfl
      rw [hstep, hq4x_img]

/-- Lemma 2.2 (de Bondt, combining Lemmas 3.1–3.3): if two distinct corank-2 sets
`Q \ {q₁, p}` and `Q \ {q₁, q}` resist compression by all words of length `≤ 4`, then
every letter preserves `Q \ {q₁, q₂, q₃}` and `{q₁, q₂, q₃}`, contradicting synchronization. -/
private lemma pin_lemma_2_2 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    {A : DFA Q α} (P : PinData A) (hsync : IsSynchronizing A)
    (p q : Q) (hp1 : p ≠ P.q1) (hq1 : q ≠ P.q1) (hpq : p ≠ q)
    (hp4 : ∀ m : List α, m.length ≤ 4 →
      (imgSet A m ((Finset.univ.erase P.q1).erase p)).card = Fintype.card Q - 2)
    (hq4 : ∀ m : List α, m.length ≤ 4 →
      (imgSet A m ((Finset.univ.erase P.q1).erase q)).card = Fintype.card Q - 2) :
    False := by
  obtain ⟨hy_bij, h1y⟩ := pin_y_props P
  obtain ⟨hz_bij, h2z, h1z_cases⟩ := pin_z_props P
  -- Core uniqueness of `{p, q}` among 2-subsets of `Q \ {q₁}` merged in length `≤ 4`
  have pair_eq_pq : ∀ (R : Finset Q), R ⊆ Finset.univ.erase P.q1 → R.card = 2 →
      (∃ m : List α, m.length ≤ 3 ∧ imgSet A m R = {P.q1, P.q2}) →
      R = {p, q} := by
    intro R hRsub hRcard ⟨m, hmlen, hmimg⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hRcard
    have ha1 : a ≠ P.q1 := (Finset.mem_erase.mp (hRsub (by simp))).1
    have hb1 : b ≠ P.q1 := (Finset.mem_erase.mp (hRsub (by simp))).1
    have hmerge : evalWord A a (m ++ [P.x]) = evalWord A b (m ++ [P.x]) := by
      have ha_mem : evalWord A a m ∈ ({P.q1, P.q2} : Finset Q) := by
        rw [← hmimg]; exact mem_imgSet.mpr ⟨a, by simp, rfl⟩
      have hb_mem : evalWord A b m ∈ ({P.q1, P.q2} : Finset Q) := by
        rw [← hmimg]; exact mem_imgSet.mpr ⟨b, by simp, rfl⟩
      simp only [evalWord_append, evalWord_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      rcases ha_mem with ha' | ha' <;> rcases hb_mem with hb' | hb' <;>
        simp [ha', hb', P.h12x]
    have hlen4 : (m ++ [P.x]).length ≤ 4 := by simp; omega
    have hp_in : p ∈ ({a, b} : Finset Q) := by
      by_contra hnp
      have ha_in : a ∈ (Finset.univ.erase P.q1).erase p :=
        Finset.mem_erase.mpr ⟨fun h => hnp (by simp [h]), Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a⟩⟩
      have hb_in : b ∈ (Finset.univ.erase P.q1).erase p :=
        Finset.mem_erase.mpr ⟨fun h => hnp (by simp [h]), Finset.mem_erase.mpr ⟨hb1, Finset.mem_univ b⟩⟩
      have hlt := card_imgSet_lt_of_pair_merge A ((Finset.univ.erase P.q1).erase p)
        (m ++ [P.x]) ha_in hb_in hab hmerge
      rw [hp4 _ hlen4, card_univ_erase_pair hp1.symm] at hlt
      omega
    have hq_in : q ∈ ({a, b} : Finset Q) := by
      by_contra hnq
      have ha_in : a ∈ (Finset.univ.erase P.q1).erase q :=
        Finset.mem_erase.mpr ⟨fun h => hnq (by simp [h]), Finset.mem_erase.mpr ⟨ha1, Finset.mem_univ a⟩⟩
      have hb_in : b ∈ (Finset.univ.erase P.q1).erase q :=
        Finset.mem_erase.mpr ⟨fun h => hnq (by simp [h]), Finset.mem_erase.mpr ⟨hb1, Finset.mem_univ b⟩⟩
      have hlt := card_imgSet_lt_of_pair_merge A ((Finset.univ.erase P.q1).erase q)
        (m ++ [P.x]) ha_in hb_in hab hmerge
      rw [hq4 _ hlen4, card_univ_erase_pair hq1.symm] at hlt
      omega
    have hsub_pq : ({p, q} : Finset Q) ⊆ {a, b} := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hp_in
      · exact hq_in
    exact (Finset.eq_of_subset_of_card_le hsub_pq (by
      rw [Finset.card_pair hpq, Finset.card_pair hab])).symm
  -- Pulling back a 2-subset `T ⊆ U` across a bijection `u : univ.erase q1 → U` yields `{p, q}`
  have pull_eq_pq : ∀ (u : List α) (U T : Finset Q),
      imgSet A u (Finset.univ.erase P.q1) = U → U.card = Fintype.card Q - 1 →
      T ⊆ U → T.card = 2 →
      (∃ m : List α, (u ++ m).length ≤ 3 ∧ imgSet A m T = {P.q1, P.q2}) →
      imgSet A u {p, q} = T := by
    intro u U T hU hUcard hTU hTcard ⟨m, humlen, hmT⟩
    have hinjU : Set.InjOn (fun v => evalWord A v u) (Finset.univ.erase P.q1) := by
      apply Finset.injOn_of_card_image_eq
      change (imgSet A u (Finset.univ.erase P.q1)).card = (Finset.univ.erase P.q1).card
      rw [hU, hUcard, card_univ_erase]
    let R : Finset Q := (Finset.univ.erase P.q1).filter (fun v => evalWord A v u ∈ T)
    have hRsub : R ⊆ Finset.univ.erase P.q1 := Finset.filter_subset _ _
    have hRu : imgSet A u R = T := by
      ext v
      simp only [mem_imgSet, R, Finset.mem_filter]
      constructor
      · rintro ⟨w, ⟨_, hwT⟩, rfl⟩; exact hwT
      · intro hvT
        have hvU : v ∈ imgSet A u (Finset.univ.erase P.q1) := hU ▸ hTU hvT
        obtain ⟨w, hw1, hwu⟩ := mem_imgSet.mp hvU
        exact ⟨w, ⟨hw1, hwu.symm ▸ hvT⟩, hwu⟩
    have hRcard : R.card = 2 := by
      have hbij : (imgSet A u R).card = R.card :=
        Finset.card_image_of_injOn (hinjU.mono (Finset.coe_subset.mpr hRsub))
      rw [hRu, hTcard] at hbij
      exact hbij.symm
    have hReq : R = {p, q} := pair_eq_pq R hRsub hRcard ⟨u ++ m, humlen, by rw [imgSet_append, hRu, hmT]⟩
    rw [← hReq, hRu]
  -- Lemma 3.1(i): `{p, q} · yz = {q1, q2}` and every `s` fixing `Q \ {q1}` fixes `{p, q}`
  have hyz_bij : Function.Bijective (fun v => evalWord A v [P.y, P.z]) := by
    have hcomp : (fun v => evalWord A v [P.y, P.z]) = (fun v => A.δ v P.z) ∘ (fun v => A.δ v P.y) := rfl
    rw [hcomp]
    exact hz_bij.comp hy_bij
  have hpq_yz : imgSet A [P.y, P.z] {p, q} = {P.q1, P.q2} := by
    let T : Finset Q := preimgSet A [P.y, P.z] {P.q1, P.q2}
    have hTsub : T ⊆ Finset.univ.erase P.q1 := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
      intro hv1
      subst hv1
      have hm := mem_preimgSet.mp hv
      have h1yz : evalWord A P.q1 [P.y, P.z] = P.q3 := by
        simp [evalWord, h1y, h2z]
      rw [h1yz] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h
      · exact P.h13.symm h
      · exact P.h23.symm h
    have hTcard : T.card = 2 := by
      rw [card_preimgSet_eq_card_of_bijective A [P.y, P.z] {P.q1, P.q2} hyz_bij,
        Finset.card_pair P.h12]
    have hTimg : imgSet A [P.y, P.z] T = {P.q1, P.q2} := by
      ext v
      simp only [mem_imgSet, T, mem_preimgSet]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hv
        obtain ⟨u, hu⟩ := hyz_bij.2 v
        dsimp only at hu
        exact ⟨u, by rw [hu]; exact hv, hu⟩
    have hTeq : T = {p, q} := pair_eq_pq T hTsub hTcard ⟨[P.y, P.z], by simp, hTimg⟩
    rw [← hTeq, hTimg]
  have h31i : ∀ s : α, imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 →
      imgSet A [s] {p, q} = {p, q} := by
    intro s hs
    exact pull_eq_pq [s] (Finset.univ.erase P.q1) {p, q} hs (card_univ_erase P.q1)
      (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ _⟩
          · exact Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ _⟩)
      (Finset.card_pair hpq) ⟨[P.y, P.z], by simp, hpq_yz⟩
  -- Lemma 3.1(ii): `{p', q'} · z = {q1, q2}` and every `s` sending `Q \ {q1} → Q \ {q2}` sends `{p, q} → {p', q'}`
  have hy_q1 : imgSet A [P.y] (Finset.univ.erase P.q1) = Finset.univ.erase P.q2 := by
    have h1 : imgSet A [P.x, P.y] Finset.univ = imgSet A [P.y] (Finset.univ.erase P.q1) := by
      rw [← P.hQx, ← imgSet_append]; rfl
    rw [← h1, P.hQxy]
  let pq' : Finset Q := imgSet A [P.y] {p, q}
  have hpq'_card : pq'.card = 2 := by
    dsimp [pq']
    rw [imgSet_pair, evalWord_singleton, evalWord_singleton, Finset.card_pair (fun h => hpq (hy_bij.1 h))]
  have hpq'_sub : pq' ⊆ Finset.univ.erase P.q2 := by
    dsimp [pq']
    rw [← hy_q1]
    refine imgSet_mono A [P.y] ?_
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hp1, Finset.mem_univ _⟩
    · exact Finset.mem_erase.mpr ⟨hq1, Finset.mem_univ _⟩
  have hpq'_z : imgSet A [P.z] pq' = {P.q1, P.q2} := by
    dsimp [pq']
    rw [← imgSet_append]
    exact hpq_yz
  have h31ii : ∀ s : α, imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q2 →
      imgSet A [s] {p, q} = pq' := by
    intro s hs
    exact pull_eq_pq [s] (Finset.univ.erase P.q2) pq' hs (card_univ_erase P.q2)
      hpq'_sub hpq'_card ⟨[P.z], by simp, hpq'_z⟩
  -- Lemma 3.1(iii): `q1 ∈ pq'` and `q2 ∈ {p, q}`
  have hq1_in_pq' : P.q1 ∈ pq' := by
    have hz1_in : A.δ P.q1 P.z ∈ imgSet A [P.z] pq' := by
      rw [hpq'_z]
      rcases h1z_cases with h | h <;> simp [h]
    obtain ⟨v, hv, hvz⟩ := mem_imgSet.mp hz1_in
    have : v = P.q1 := hz_bij.1 hvz
    exact this ▸ hv
  have hq2_in_pq : P.q2 ∈ ({p, q} : Finset Q) := by
    by_contra hnot2
    have hpq_sub2 : ({p, q} : Finset Q) ⊆ Finset.univ.erase P.q2 := by
      intro v hv
      exact Finset.mem_erase.mpr ⟨fun h => hnot2 (h ▸ hv), Finset.mem_univ v⟩
    have heq : pq' = {p, q} :=
      pull_eq_pq [P.y] (Finset.univ.erase P.q2) {p, q} hy_q1 (card_univ_erase P.q2)
        hpq_sub2 (Finset.card_pair hpq) ⟨[P.y, P.z], by simp, hpq_yz⟩
    have hq1_in : P.q1 ∈ ({p, q} : Finset Q) := heq ▸ hq1_in_pq'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_in
    rcases hq1_in with h | h
    · exact hp1 h.symm
    · exact hq1 h.symm
  -- Lemma 3.2: `{p, q} = {q2, q3}` and `pq' = {q1, q3}`
  have h32 : ({p, q} : Finset Q) = {P.q2, P.q3} ∧ pq' = {P.q1, P.q3} := by
    obtain ⟨e, he2, hpq_eq⟩ : ∃ e : Q, e ≠ P.q2 ∧ ({p, q} : Finset Q) = {P.q2, e} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq2_in_pq
      rcases hq2_in_pq with h | h
      · exact ⟨q, by rw [h]; exact hpq.symm, by rw [h]⟩
      · exact ⟨p, by rw [h]; exact hpq, by rw [h]; exact Finset.pair_comm p q⟩
    obtain ⟨c', hc'1, hpq'_eq⟩ : ∃ c' : Q, c' ≠ P.q1 ∧ pq' = {P.q1, c'} := by
      obtain ⟨u, v, huv, hpq'_uv⟩ := Finset.card_eq_two.mp hpq'_card
      rw [hpq'_uv] at hq1_in_pq'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_in_pq'
      rcases hq1_in_pq' with h | h
      · exact ⟨v, by rw [h]; exact huv.symm, by rw [h]; exact hpq'_uv⟩
      · exact ⟨u, by rw [h]; exact huv, by rw [h]; exact hpq'_uv.trans (Finset.pair_comm u v)⟩
    have hz_full : imgSet A [P.z] Finset.univ = Finset.univ := by
      ext v; simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]; exact hz_bij.2 v
    rcases h1z_cases with h1z1 | h1z2
    · have hz_fix1 : imgSet A [P.z] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 := by
        rw [imgSet_erase_of_injOn A [P.z] Finset.univ P.q1
          (fun a _ b _ h => hz_bij.1 h) (Finset.mem_univ P.q1), hz_full]
        simpa [evalWord_singleton] using congrArg Finset.univ.erase h1z1
      have hz_pq : imgSet A [P.z] {P.q2, e} = {P.q2, e} := by
        rw [← hpq_eq]; exact h31i P.z hz_fix1
      rw [imgSet_pair] at hz_pq
      have h3_in : P.q3 ∈ ({P.q2, e} : Finset Q) := by
        rw [← hz_pq]
        simp [h2z]
      have he3 : e = P.q3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3_in
        rcases h3_in with h | h
        · exact absurd h.symm P.h23
        · exact h.symm
      subst he3
      have h3z2 : A.δ P.q3 P.z = P.q2 := by
        have h2_in : P.q2 ∈ ({A.δ P.q2 P.z, A.δ P.q3 P.z} : Finset Q) := by
          rw [← evalWord_singleton A P.q2 P.z, ← evalWord_singleton A P.q3 P.z, hz_pq]
          simp
        simp only [Finset.mem_insert, Finset.mem_singleton, h2z] at h2_in
        rcases h2_in with h | h
        · exact absurd h P.h23
        · exact h.symm
      have hc'3 : c' = P.q3 := by
        have hz_pq' : ({A.δ P.q1 P.z, A.δ c' P.z} : Finset Q) = {P.q1, P.q2} := by
          simpa [imgSet_pair, evalWord_singleton, hpq'_eq] using hpq'_z
        have h2_in : P.q2 ∈ ({P.q1, A.δ c' P.z} : Finset Q) := by
          rw [← h1z1, hz_pq']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2_in
        rcases h2_in with h | h
        · exact absurd h.symm P.h12
        · exact hz_bij.1 (h.symm.trans h3z2.symm)
      subst hc'3
      exact ⟨hpq_eq, hpq'_eq⟩
    · have hz_to2 : imgSet A [P.z] (Finset.univ.erase P.q1) = Finset.univ.erase P.q2 := by
        rw [imgSet_erase_of_injOn A [P.z] Finset.univ P.q1
          (fun a _ b _ h => hz_bij.1 h) (Finset.mem_univ P.q1), hz_full]
        simpa [evalWord_singleton] using congrArg Finset.univ.erase h1z2
      have hz_pq : ({A.δ P.q2 P.z, A.δ e P.z} : Finset Q) = {P.q1, c'} := by
        have h := h31ii P.z hz_to2
        rw [hpq_eq, hpq'_eq, imgSet_pair] at h
        simpa [evalWord_singleton] using h
      have h3_in : P.q3 ∈ ({P.q1, c'} : Finset Q) := by
        rw [← hz_pq, h2z]; simp
      have hc'3 : c' = P.q3 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3_in
        rcases h3_in with h | h
        · exact absurd h.symm P.h13
        · exact h.symm
      subst hc'3
      have hez1 : A.δ e P.z = P.q1 := by
        have h1_in : P.q1 ∈ ({P.q3, A.δ e P.z} : Finset Q) := by
          rw [← h2z, hz_pq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in
        rcases h1_in with h | h
        · exact absurd h P.h13
        · exact h.symm
      have he3 : e = P.q3 := by
        have hz_pq' : ({A.δ P.q1 P.z, A.δ P.q3 P.z} : Finset Q) = {P.q1, P.q2} := by
          simpa [imgSet_pair, evalWord_singleton, hpq'_eq] using hpq'_z
        have h1_in : P.q1 ∈ ({P.q2, A.δ P.q3 P.z} : Finset Q) := by
          rw [← h1z2, hz_pq']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in
        rcases h1_in with h | h
        · exact absurd h P.h12
        · exact hz_bij.1 (hez1.trans h)
      subst he3
      exact ⟨hpq_eq, hpq'_eq⟩
  -- Lemma 3.3: every letter `s` preserves `{q1, q2, q3}` and maps `Q \ {q1, q2, q3}` onto itself
  let C : Finset Q := {P.q1, P.q2, P.q3}
  have h33 : ∀ s : α, imgSet A [s] C ⊆ C ∧ imgSet A [s] (Finset.univ \ C) = Finset.univ \ C := by
    intro s
    have hs_inv : ∀ (V : Finset Q) (r : Q),
        imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase r →
        imgSet A [s] {P.q2, P.q3} = V →
        V ⊆ Finset.univ.erase r →
        Finset.univ.erase r \ V = Finset.univ \ C →
        imgSet A [s] (Finset.univ \ C) = Finset.univ \ C := by
      intro V r hs1 hs23 hVsub hdiff
      have hdecomp : Finset.univ \ C = Finset.univ.erase P.q1 \ {P.q2, P.q3} := by
        ext v
        simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hinj1 : Set.InjOn (fun v => evalWord A v [s]) (Finset.univ.erase P.q1) := by
        apply Finset.injOn_of_card_image_eq
        change (imgSet A [s] (Finset.univ.erase P.q1)).card = (Finset.univ.erase P.q1).card
        rw [hs1, card_univ_erase, card_univ_erase]
      have h23sub : ({P.q2, P.q3} : Finset Q) ⊆ Finset.univ.erase P.q1 := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨P.h12.symm, Finset.mem_univ _⟩
        · exact Finset.mem_erase.mpr ⟨P.h13.symm, Finset.mem_univ _⟩
      calc imgSet A [s] (Finset.univ \ C)
          = imgSet A [s] (Finset.univ.erase P.q1 \ {P.q2, P.q3}) := by rw [hdecomp]
        _ = imgSet A [s] (Finset.univ.erase P.q1) \ imgSet A [s] {P.q2, P.q3} :=
            imgSet_sdiff_of_injOn A [s] _ _ hinj1 h23sub
        _ = Finset.univ.erase r \ V := by rw [hs1, hs23]
        _ = Finset.univ \ C := hdiff
    rcases pin_lemma_2_1 P s with ⟨hbij, h1s⟩ | ⟨_, hq1_eq, _, h12s⟩
    · have hs_full : imgSet A [s] Finset.univ = Finset.univ := by
        ext v; simp only [mem_imgSet, Finset.mem_univ, true_and, iff_true]; exact hbij.2 v
      rcases h1s with h11 | h12
      · have hs1 : imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q1 := by
          rw [imgSet_erase_of_injOn A [s] Finset.univ P.q1
            (fun a _ b _ h => hbij.1 h) (Finset.mem_univ P.q1), hs_full]
          simpa [evalWord_singleton] using congrArg Finset.univ.erase h11
        have hs23 : imgSet A [s] {P.q2, P.q3} = {P.q2, P.q3} := by
          rw [← h32.1]; exact h31i s hs1
        refine ⟨?_, hs_inv {P.q2, P.q3} P.q1 hs1 hs23
          (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨P.h12.symm, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨P.h13.symm, Finset.mem_univ _⟩)
          (by ext v; simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_imgSet.mp hv
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | hu23
        · simp [C, h11]
        · have hm : evalWord A u [s] ∈ ({P.q2, P.q3} : Finset Q) := by
            rw [← hs23]; exact mem_imgSet.mpr ⟨u, by simpa using hu23, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> simp [C, h]
      · have hs1 : imgSet A [s] (Finset.univ.erase P.q1) = Finset.univ.erase P.q2 := by
          rw [imgSet_erase_of_injOn A [s] Finset.univ P.q1
            (fun a _ b _ h => hbij.1 h) (Finset.mem_univ P.q1), hs_full]
          simpa [evalWord_singleton] using congrArg Finset.univ.erase h12
        have hs23 : imgSet A [s] {P.q2, P.q3} = {P.q1, P.q3} := by
          rw [← h32.1, ← h32.2]; exact h31ii s hs1
        refine ⟨?_, hs_inv {P.q1, P.q3} P.q2 hs1 hs23
          (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
              rcases hv with rfl | rfl
              · exact Finset.mem_erase.mpr ⟨P.h12, Finset.mem_univ _⟩
              · exact Finset.mem_erase.mpr ⟨P.h23.symm, Finset.mem_univ _⟩)
          (by ext v; simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
        intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_imgSet.mp hv
        simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | hu23
        · simp [C, h12]
        · have hm : evalWord A u [s] ∈ ({P.q1, P.q3} : Finset Q) := by
            rw [← hs23]; exact mem_imgSet.mpr ⟨u, by simpa using hu23, rfl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> simp [C, h]
    · have hs23 : imgSet A [s] {P.q2, P.q3} = {P.q2, P.q3} := by
        rw [← h32.1]; exact h31i s hq1_eq
      refine ⟨?_, hs_inv {P.q2, P.q3} P.q1 hq1_eq hs23
        (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨P.h12.symm, Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨P.h13.symm, Finset.mem_univ _⟩)
        (by ext v; simp only [C, Finset.mem_sdiff, Finset.mem_univ, true_and,
              Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; tauto)⟩
      intro v hv
      obtain ⟨u, hu, rfl⟩ := mem_imgSet.mp hv
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | hu23
      · have hm : A.δ P.q2 s ∈ ({P.q2, P.q3} : Finset Q) := by
          rw [← hs23]; exact mem_imgSet.mpr ⟨P.q2, by simp, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> simp [C, h12s, h]
      · have hm : evalWord A u [s] ∈ ({P.q2, P.q3} : Finset Q) := by
          rw [← hs23]; exact mem_imgSet.mpr ⟨u, by simpa using hu23, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h <;> simp [C, h]
  -- Contradiction with synchronization (`|Q| ≥ 4`)
  have hkeep : ∀ w : List α,
      imgSet A w C ⊆ C ∧ imgSet A w (Finset.univ \ C) = Finset.univ \ C := by
    intro w
    induction w with
    | nil => simp [imgSet_nil]
    | cons s t ih =>
      refine ⟨?_, ?_⟩
      · rw [imgSet_cons]
        exact le_trans (imgSet_mono A t (h33 s).1) ih.1
      · rw [imgSet_cons, (h33 s).2, ih.2]
  obtain ⟨ws, hws⟩ := hsync
  unfold IsSyncWord at hws
  have hq1_in_C : evalWord A P.q1 ws ∈ C :=
    (hkeep ws).1 (mem_imgSet.mpr ⟨P.q1, by simp [C], rfl⟩)
  have hq1_in_img : evalWord A P.q1 ws ∈ imgSet A ws Finset.univ :=
    mem_imgSet.mpr ⟨P.q1, Finset.mem_univ P.q1, rfl⟩
  have hrest_sub : Finset.univ \ C ⊆ imgSet A ws Finset.univ := by
    rw [← (hkeep ws).2]
    exact imgSet_mono A ws (Finset.subset_univ _)
  have hC_card : C.card = 3 := by
    dsimp [C]
    rw [Finset.card_insert_of_notMem (by simp [P.h12, P.h13]), Finset.card_pair P.h23]
  have hrest_card : (Finset.univ \ C).card = Fintype.card Q - 3 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hC_card]
  have hrest_ne : (Finset.univ \ C).Nonempty := by
    rw [← Finset.card_pos, hrest_card]
    have := P.hn
    omega
  obtain ⟨r, hr⟩ := hrest_ne
  have hr_ne : r ≠ evalWord A P.q1 ws := fun h =>
    (Finset.mem_sdiff.mp hr).2 (h ▸ hq1_in_C)
  have hpair_sub : ({r, evalWord A P.q1 ws} : Finset Q) ⊆ imgSet A ws Finset.univ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hrest_sub hr
    · exact hq1_in_img
  have h2le : 2 ≤ (imgSet A ws Finset.univ).card := by
    have := Finset.card_le_card hpair_sub
    rwa [Finset.card_pair hr_ne] at this
  omega

private lemma pin_rank3_bound_aux {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    PinRank3Bound A := by
  intro hn
  by_cases hex3 : ∃ w : List α, w.length ≤ 3 ∧ (imgSet A w Finset.univ).card ≤ Fintype.card Q - 2
  · obtain ⟨w, hwlen, hwcard⟩ := hex3
    by_cases h3 : (imgSet A w Finset.univ).card ≤ Fintype.card Q - 3
    · exact ⟨w, le_trans hwlen (by omega), h3⟩
    · have hcard2 : (imgSet A w Finset.univ).card = Fintype.card Q - 2 := by omega
      have hge2 : 2 ≤ (imgSet A w Finset.univ).card := by omega
      obtain ⟨m, hmlen, hmcomp⟩ := frankl_subset_comp_bound A hsync (imgSet A w Finset.univ) hge2
      have hmlen6 : m.length ≤ 6 := by
        rw [hcard2] at hmlen
        have hsub : Fintype.card Q - (Fintype.card Q - 2) = 2 := by omega
        rw [hsub] at hmlen
        exact le_trans hmlen (by decide)
      refine ⟨w ++ m, by rw [List.length_append]; omega, ?_⟩
      rw [imgSet_append]
      unfold IsCompWord at hmcomp
      omega
  · push Not at hex3
    have hno3 : ∀ w : List α, w.length ≤ 3 → Fintype.card Q - 1 ≤ (imgSet A w Finset.univ).card := by
      intro w hw
      have := hex3 w hw
      omega
    obtain ⟨P⟩ := build_pinData A hn hsync hno3
    obtain ⟨hxyzx, hq3x_ne1⟩ := pin_imgSet_xyzx P
    obtain ⟨p, hp1, hp_ne, w5, hw5len, hw5img⟩ := pin_lemma_2_3 P
    by_cases h1 : ∃ m : List α, m.length ≤ 4 ∧
        (imgSet A m ((Finset.univ.erase P.q1).erase (A.δ P.q3 P.x))).card < Fintype.card Q - 2
    · obtain ⟨m, hmlen, hmcard⟩ := h1
      refine ⟨[P.x, P.y, P.z, P.x] ++ m, by simp; omega, ?_⟩
      rw [imgSet_append, hxyzx]
      omega
    · by_cases h2 : ∃ m : List α, m.length ≤ 4 ∧
          (imgSet A m ((Finset.univ.erase P.q1).erase p)).card < Fintype.card Q - 2
      · obtain ⟨m, hmlen, hmcard⟩ := h2
        refine ⟨w5 ++ m, by rw [List.length_append, hw5len]; omega, ?_⟩
        rw [imgSet_append, hw5img]
        omega
      · push Not at h1 h2
        exfalso
        refine pin_lemma_2_2 P hsync p (A.δ P.q3 P.x) hp1 hq3x_ne1 hp_ne ?_ ?_
        · intro m hmlen
          have hge := h2 m hmlen
          have hle := le_trans (card_imgSet_le A m _) (le_of_eq (card_univ_erase_pair hp1.symm))
          omega
        · intro m hmlen
          have hge := h1 m hmlen
          have hle := le_trans (card_imgSet_le A m _) (le_of_eq (card_univ_erase_pair hq3x_ne1.symm))
          omega

end CernyAutomata

end PinRank3Proof

@[expose] public section

namespace CernyAutomata

/-- **Pin's Corank-3 Theorem (Unconditional Pure-Kernel Proof via de Bondt `arXiv:1811.11660v3`):**
    Every synchronizing finite DFA `A` satisfies `PinRank3Bound A`: whenever `4 ≤ Fintype.card Q`,
    there exists a word `w` of length at most `9` with `(imgSet A w Finset.univ).card ≤ |Q| - 3`. -/
theorem pin_rank3_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    PinRank3Bound A :=
  pin_rank3_bound_aux A hsync

/-- **Unconditional DFA-Level Pin–Frankl Bound (All `n ≥ 1`):**
    Discharges both `FranklSubsetCompBound` and `PinRank3Bound` in pure-kernel Lean 4, proving
    unconditionally (zero external hypotheses) that every synchronizing `n`-state DFA satisfies
    `rt(A) ≤ pinFrankl n` (`(n - 1)^2` for `n ≤ 3`, `(n^3 - n)/6 - 1` for `n ≥ 4`). -/
theorem pin_frankl_dfa_bound_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (pinFrankl (Fintype.card Q)) :=
  pin_frankl_dfa_bound A hn hsync (frankl_subset_comp_bound A hsync) (pin_rank3_bound A hsync)

end CernyAutomata
