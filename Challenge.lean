/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Palomar Challenge: Explicit Finite-State Bounds, Linear-Algebraic Parity Sharpenings, and Exact Compression Laws for Synchronizing Automata

Standalone Palomar challenge specification exposing the specification definitions referenced
by the 87 compared theorems of `CernyAutomata` with zero proof-helper leakage and zero tactic
blocks inside definitions (additional implementation helpers such as `cernyBlock` and
`maskToFinset` and certificate definitions such as `step5` and `stepState` remain in the
implementation library reached through `Solution.lean`).
-/

@[expose] public section

namespace CernyAutomata

/-! ## Public Definitions from `Basic.lean` -/

structure DFA (Q α : Type*) where
  /-- Transition function `δ q a`. -/
  δ : Q → α → Q

def evalWord {Q α : Type*} (A : DFA Q α) (q : Q) (w : List α) : Q :=
  w.foldl A.δ q

def imgSet {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (w : List α) (S : Finset Q) : Finset Q :=
  S.image (fun q => evalWord A q w)

def preimgSet {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (w : List α) (S : Finset Q) : Finset Q :=
  Finset.univ.filter (fun q => evalWord A q w ∈ S)

def IsSyncWord {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) : Prop :=
  (imgSet A w Finset.univ).card = 1

def IsSynchronizing {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop :=
  ∃ w : List α, IsSyncWord A w

def HasResetThresholdAtMost {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (k : ℕ) : Prop :=
  ∃ w : List α, w.length ≤ k ∧ IsSyncWord A w

def HasExactResetThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (k : ℕ) : Prop :=
  (∃ w : List α, w.length = k ∧ IsSyncWord A w) ∧
  (∀ w : List α, IsSyncWord A w → k ≤ w.length)

def IsAvoidWord {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (q : Q) (w : List α) : Prop :=
  q ∉ imgSet A w Finset.univ

def HasExactAvoidingThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (q : Q) (k : ℕ) : Prop :=
  (∃ w : List α, w.length = k ∧ IsAvoidWord A q w) ∧
  (∀ w : List α, IsAvoidWord A q w → k ≤ w.length)

def HasExactRankThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (r k : ℕ) : Prop :=
  (∃ w : List α, w.length = k ∧ (imgSet A w Finset.univ).card ≤ r) ∧
  (∀ w : List α, (imgSet A w Finset.univ).card ≤ r → k ≤ w.length)

def IsCompWord {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (S : Finset Q) (w : List α) : Prop :=
  (imgSet A w S).card < S.card

def IsExtWord {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (S : Finset Q) (w : List α) : Prop :=
  S.card < (preimgSet A w S).card

def IsSinkState {Q α : Type*} (A : DFA Q α) (z : Q) : Prop :=
  ∀ a : α, A.δ z a = z

def IsEulerian {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q] (A : DFA Q α) : Prop :=
  ∀ q : Q, (∑ a : α, (Finset.univ.filter (fun p => A.δ p a = q)).card) = Fintype.card α

def CernyDFA (n : ℕ) (hn : 2 ≤ n) : DFA (Fin n) Bool where
  δ q c :=
    match c with
    | false => if q.val = 0 then ⟨1, Nat.lt_of_succ_le hn⟩ else q
    | true => ⟨(q.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_succ_le hn))⟩

def WielandtDFA (n : ℕ) (hn : 3 ≤ n) : DFA (Fin n) Bool where
  δ q c :=
    match c with
    | false =>
      if h : q.val + 1 < n then ⟨q.val + 1, h⟩
      else ⟨1, Nat.lt_trans Nat.one_lt_two (Nat.lt_of_succ_le hn)⟩
    | true => ⟨(q.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt (Nat.lt_of_succ_le hn))⟩

def RystsovSinkDFA (n : ℕ) (hn : 2 ≤ n) : DFA (Fin n) (Fin (n - 1)) where
  δ q a :=
    if a.val = 0 then
      if q.val = 1 then ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le hn)⟩ else q
    else
      if q.val = a.val then ⟨a.val + 1, Nat.add_lt_of_lt_sub a.isLt⟩
      else if q.val = a.val + 1 then
        ⟨a.val, Nat.lt_trans (Nat.lt_succ_self a.val) (Nat.add_lt_of_lt_sub a.isLt)⟩
      else q

/-! ## Public Definitions from `PrimalDualBarrier.lean` -/

def shitovConst : ℚ := 8257 / 49923

def shitovG : ℚ := 125 / 258

def shitovX0 : ℚ := 25 / 129

def shitovH : ℚ := shitovG * (1 / 2 - shitovG)

def cubicEnvelope (x g : ℚ) : ℚ :=
  let h := g * (1 / 2 - g)
  7 / 48 + g ^ 3 / 6 - h * g / 2 - x ^ 3 / 6 + 5 * h * x / 2

def primalLam (z : ℚ) : ℚ :=
  if z < shitovX0 / 4 then
    2 * shitovX0 * z
  else
    2 * z ^ 2 + shitovX0 * z + shitovX0 ^ 2 / 8

def lemma3Upper (y z : ℚ) : ℚ :=
  2 * z ^ 2 + shitovX0 * z + shitovX0 ^ 2 / 8 + 2 * (shitovX0 - z) * y

def lemma3Bound (y z : ℚ) : ℚ :=
  primalLam z + 2 * (shitovX0 - z) * y

def primalS (k r : ℕ) : ℚ :=
  if r = 50 * k then
    ((50 * k : ℚ) + 1) / 4
  else if 50 * k < r ∧ r < 125 * k then
    1 / 2 - 1 / (4 * (r : ℚ))
  else
    0

def primalPrefixTS (k r : ℕ) : ℚ :=
  ∑ t ∈ Finset.Icc (50 * k) r, (t : ℚ) * primalS k t

def primalPhi (k : ℕ) : ℚ :=
  ∑ r ∈ Finset.Icc (50 * k) (129 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r)

def primalCubicRatio (k : ℕ) : ℚ :=
  7 / 48 + 2 * primalPhi k / (258 * (k : ℚ)) ^ 3

/-! ## Public Definitions from `ThreeRegimeQuadratic.lean` -/

def pinFrankl (n : ℕ) : ℕ :=
  if n ≤ 3 then (n - 1) ^ 2 else (n ^ 3 - n) / 6 - 1

def as24ClosedRat (n : ℕ) : ℚ :=
  shitovConst * (n : ℚ) ^ 3 + (1 / 5 : ℚ) * (n : ℚ) ^ 2

def as24ClosedPoly (n : ℕ) : ℕ :=
  (41285 * n ^ 3 + 49923 * n ^ 2) / 249615

def threeRegimeClosedPoly (n : ℕ) : ℕ :=
  (41285 * n ^ 3 + 349461 * n ^ 2) / 249615

def szykulaPoly (n : ℕ) : ℕ :=
  (85059 * n ^ 3 + 90024 * n ^ 2 + 196504 * n - 10648) / 511104

def oneSixthPoly (n : ℕ) : ℕ :=
  (49542 * n ^ 3 + 49923 * n ^ 2) / 299538

def harmonicSum (β γ : ℕ) : ℚ :=
  ∑ r ∈ Finset.Ico β γ, (1 : ℚ) / ((r : ℚ) + 1)

def dualUpperBound (n ρ β γ : ℕ) : ℚ :=
  let m := (n - 1) / 2
  let K : ℚ := (γ * (m - γ + 1) : ℕ)
  1 + (2 * K + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1)
    + ((n : ℚ) ^ 3 - (n : ℚ)) / 6
    - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6
    - (K / 2 * ((γ : ℚ) - (β : ℚ)) - K * harmonicSum β γ)
    - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6

structure SinkFreeCorankProfile (n : ℕ) where
  /-- Corank gaps `δ j = λ_{j+1} - λ_j` for `0 ≤ j < n - 1`. -/
  δ : ℕ → ℕ
  /-- Base gap `δ 0 = 1`. -/
  δ_zero : δ 0 = 1
  /-- Frankl's bound `δ j ≤ (j + 1)(j + 2)/2` for all `0 ≤ j < n - 1`. -/
  δ_frankl : ∀ j : ℕ, j < n - 1 → δ j ≤ (j + 1) * (j + 2) / 2
  /-- Derived parity-bin corank-gap inequality (proved directly on synchronizing sink-free DFAs
      from `szykula_lemma2` and `FranklSubsetCompBound` in `SinkFreeDFABridge`): if `ρ ∈ [1, m]`
      is minimal with `δ ρ > 2m`, then for every `r ∈ [ρ, m]`,
      `δ r ≤ 1 + 2 r + 2 ∑_{t=1}^r t s_t`. -/
  avoid_or_compress :
    ∀ ρ : ℕ, 1 ≤ ρ → ρ ≤ (n - 1) / 2 →
      2 * ((n - 1) / 2) < δ ρ →
      (∀ j : ℕ, 1 ≤ j → j < ρ → δ j ≤ 2 * ((n - 1) / 2)) →
      ∀ r : ℕ, ρ ≤ r → r ≤ (n - 1) / 2 →
        δ r ≤ 1 + 2 * r +
          2 * ∑ t ∈ Finset.Icc 1 r,
            t * ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card

def SinkFreeCorankProfile.totalReset {n : ℕ} (P : SinkFreeCorankProfile n) : ℕ :=
  ∑ j ∈ Finset.range (n - 1), P.δ j

/-! ## Public Definitions from `RREFAndPowerOfTwo.lean` -/

def charVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ S then 1 else 0

def onesVec (n : ℕ) : Fin n → ℚ :=
  fun _ => 1

def IsZeroOne {n : ℕ} (v : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, v i = 0 ∨ v i = 1

def sumFunctional (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ i : Fin n, v i
  map_add' u v := Finset.sum_add_distrib (s := Finset.univ) (f := u) (g := v)
  map_smul' c v := Eq.symm (Finset.smul_sum (r := c) (f := v) (s := Finset.univ))

def zeroSumSubspace (n : ℕ) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (sumFunctional n)

def zeroAtSubspace {n : ℕ} (q : Fin n) : Submodule ℚ (Fin n → ℚ) :=
  LinearMap.ker (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ)

def coordEval {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (i : Fin n) : Module.Dual ℚ V where
  toFun v := v.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def restrictCoords {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n)) :
    V →ₗ[ℚ] (I → ℚ) where
  toFun v i := v.1 i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def c5CollisionS1 : Finset (Fin 5) := {0, 1, 2, 3}

def c5CollisionS2 : Finset (Fin 5) := {1, 2, 3}

def eulerianBound (n : ℕ) : ℕ :=
  n ^ 2 + 2 ^ (Nat.log 2 (n - 1) + 1) - (Nat.log 2 (n - 1) + 2) * n - 1

def isPow2Ge4 (n : ℕ) : Prop :=
  4 ≤ n ∧ n = 2 ^ Nat.log 2 n

instance (n : ℕ) : Decidable (isPow2Ge4 n) :=
  inferInstanceAs (Decidable (4 ≤ n ∧ n = 2 ^ Nat.log 2 n))
def eulerianBoundPow2 (n : ℕ) : ℕ :=
  if isPow2Ge4 n then eulerianBound n - 1 else eulerianBound n
def avoidingBound (n : ℕ) : ℕ :=
  (n - 2) * (n - 1 - Nat.log 2 (n - 3)) + 2 ^ (Nat.log 2 (n - 3) + 1)
/-! ## Public Definitions from `AutomatonBounds.lean` -/
def IsPseudoEulerian {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q]
    (A : DFA Q α) : Prop :=
  ∃ w : α → ℚ, (∀ a : α, 0 < w a) ∧ (∑ a : α, w a) = 1 ∧
    ∀ q : Q, (∑ a : α, ((Finset.univ.filter (fun p : Q => A.δ p a = q)).card : ℚ) * w a) = 1
def IsStronglyConnected {Q α : Type*} (A : DFA Q α) : Prop :=
  ∀ p q : Q, ∃ w : List α, evalWord A p w = q
def HasAvoidingThresholdAtMost {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (q : Q) (k : ℕ) : Prop :=
  ∃ w : List α, w.length ≤ k ∧ IsAvoidWord A q w
/-! ## Public Definitions from `CernyWielandtLaws.lean` -/
def cmaxCerny (n k : ℕ) : ℕ :=
  (n / k) * (2 * n + 1 - k * (n / k + 1))
def cmaxWielandt (n k : ℕ) : ℕ :=
  (n / k) * (2 * n - k * (n / k + 1)) + 1
def prefixSubset (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun x : Fin n => x.val < s)
/-! ## Public Definitions from `ExtremalWitnesses.lean` -/
def eul4Witness1 : DFA (Fin 4) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 0
    | false, 2 => 3
    | false, _ => 2
    | true, 0 => 1
    | true, 1 => 2
    | true, 2 => 3
    | true, _ => 1
def eul4Witness2 : DFA (Fin 4) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 2
    | false, 2 => 0
    | false, _ => 3
    | true, 0 => 1
    | true, 1 => 1
    | true, 2 => 3
    | true, _ => 2
def tern3AvoidWitness : DFA (Fin 3) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, _ => 0
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, _ => 1
    | _, 0 => 0
    | _, 1 => 1
    | _, _ => 0
def eul6Witness : DFA (Fin 6) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 1
    | false, 2 => 3
    | false, 3 => 4
    | false, 4 => 3
    | false, _ => 2
    | true, 0 => 1
    | true, 1 => 2
    | true, 2 => 0
    | true, 3 => 5
    | true, 4 => 4
    | true, _ => 5
def martyugin7Witness : DFA (Fin 7) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 2
    | false, 2 => 1
    | false, 3 => 0
    | false, 4 => 4
    | false, 5 => 6
    | false, _ => 5
    | true, 0 => 1
    | true, 1 => 3
    | true, 2 => 4
    | true, 3 => 5
    | true, 4 => 2
    | true, 5 => 3
    | true, _ => 6
def sink5Witness : DFA (Fin 5) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 0
    | false, 2 => 1
    | false, 3 => 4
    | false, _ => 3
    | true, 0 => 0
    | true, 1 => 3
    | true, 2 => 3
    | true, 3 => 2
    | true, _ => 4
def sink6Witness : DFA (Fin 6) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 0
    | false, 2 => 1
    | false, 3 => 4
    | false, 4 => 5
    | false, _ => 3
    | true, 0 => 0
    | true, 1 => 3
    | true, 2 => 3
    | true, 3 => 2
    | true, 4 => 5
    | true, _ => 4
/-! ## Public Definitions from `KariCorank.lean` -/
def kari6DFA : DFA (Fin 6) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 1
    | false, 1 => 2
    | false, 2 => 0
    | false, 3 => 4
    | false, 4 => 5
    | false, _ => 3
    | true, 0 => 0
    | true, 1 => 1
    | true, 2 => 5
    | true, 3 => 3
    | true, 4 => 2
    | true, _ => 2
/-! ## Public Definitions from `SinkFreeDFABridge.lean` -/
/-- A DFA is sink-free if no state is fixed by every letter. -/
def IsSinkFree {Q α : Type*} (A : DFA Q α) : Prop :=
  ∀ z : Q, ¬ IsSinkState A z
/-- Atomic external published theorem (Frankl 1982, Eur. J. Comb. 3(2), 125–127):
    every subset `S` of size `≥ 2` in a synchronizing `n`-state DFA admits a compressing word
    of length at most `(n - |S| + 1)(n - |S| + 2) / 2`. -/
def FranklSubsetCompBound {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop :=
  ∀ S : Finset Q, 2 ≤ S.card →
    ∃ w : List α,
      w.length ≤ (Fintype.card Q - S.card + 1) * (Fintype.card Q - S.card + 2) / 2 ∧
      IsCompWord A S w
/-- Atomic external theorem (original claim in Pin's 1981 thesis and Pin 1983,
    Ann. Discrete Math. 17, 535–548, which did not publish a self-contained proof;
    publicly available self-contained proof in de Bondt, arXiv:1811.11660, v1 2018 / v3 2022;
    strengthening the `(n^3 - n)/6` subset-compression bound of Frankl 1982 and
    Klyachko–Rystsov–Spivak 1987 by `-1` for `n ≥ 4`):
    every synchronizing `n`-state DFA with `n ≥ 4` admits a word of length at most `9`
    reaching image cardinality (rank) at most `n - 3` (corank `≥ 3`). -/
def PinRank3Bound {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop :=
  4 ≤ Fintype.card Q →
    ∃ w : List α, w.length ≤ 9 ∧ (imgSet A w Finset.univ).card ≤ Fintype.card Q - 3
/-! ## Public Definitions from `SmallProfiles.lean` -/
/-- Exact worst-case subset compression threshold `c_max(A, k) = d`:
    every `k`-subset admits a compressing word of length `≤ d`, and some `k`-subset
    requires length `≥ d` to compress. -/
def HasExactCompThreshold {Q α : Type*} [DecidableEq Q]
    (A : DFA Q α) (k d : ℕ) : Prop :=
  (∀ S : Finset Q, S.card = k → ∃ w : List α, w.length ≤ d ∧ IsCompWord A S w) ∧
  (∃ S : Finset Q, S.card = k ∧ ∀ w : List α, IsCompWord A S w → d ≤ w.length)
/-- Exact worst-case subset extension threshold `e_max(A, s) = d`:
    every `s`-subset admits an extending word of length `≤ d`, and some `s`-subset
    requires length `≥ d` to extend. -/
def HasExactExtThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (s d : ℕ) : Prop :=
  (∀ S : Finset Q, S.card = s → ∃ w : List α, w.length ≤ d ∧ IsExtWord A S w) ∧
  (∃ S : Finset Q, S.card = s ∧ ∀ w : List α, IsExtWord A S w → d ≤ w.length)
/-- Černý–Pirická–Rosenauerová 3-state binary sporadic extremal `B_3`. -/
def b3DFA : DFA (Fin 3) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 1
    | false, 1 => 0
    | false, _ => 0
    | true, 0 => 2
    | true, 1 => 0
    | true, _ => 1
/-- Kisielewicz–Szykuła 3-state ternary sporadic extremal `T_{3,1}`. -/
def t31DFA : DFA (Fin 3) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 0
    | 0, 1 => 0
    | 0, _ => 2
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, _ => 2
    | _, 0 => 2
    | _, 1 => 1
    | _, _ => 0
/-- Kisielewicz–Szykuła 3-state ternary sporadic extremal `T_{3,2}`. -/
def t32DFA : DFA (Fin 3) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 0
    | 0, 1 => 2
    | 0, _ => 1
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, _ => 0
    | _, 0 => 1
    | _, 1 => 0
    | _, _ => 2
/-- Černý–Pirická–Rosenauerová 4-state binary sporadic extremal `CPR_4`. -/
def cpr4DFA : DFA (Fin 4) Bool where
  δ q c :=
    match c, q.val with
    | false, 0 => 0
    | false, 1 => 2
    | false, 2 => 3
    | false, _ => 1
    | true, 0 => 1
    | true, 1 => 0
    | true, 2 => 2
    | true, _ => 0
/-- Kisielewicz–Szykuła 4-state ternary sporadic extremal `T_{4,1}`. -/
def t41DFA : DFA (Fin 4) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 3
    | 0, _ => 2
    | 1, 0 => 0
    | 1, 1 => 2
    | 1, 2 => 1
    | 1, _ => 1
    | _, 0 => 2
    | _, 1 => 1
    | _, 2 => 0
    | _, _ => 3
/-- Kisielewicz–Szykuła 4-state ternary sporadic extremal `T_{4,2}`. -/
def t42DFA : DFA (Fin 4) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 0
    | 0, 1 => 1
    | 0, 2 => 3
    | 0, _ => 2
    | 1, 0 => 2
    | 1, 1 => 3
    | 1, 2 => 0
    | 1, _ => 1
    | _, 0 => 3
    | _, 1 => 2
    | _, 2 => 0
    | _, _ => 2
/-- Roman's 5-state ternary sporadic extremal `R_5`. -/
def roman5DFA : DFA (Fin 5) (Fin 3) where
  δ q c :=
    match c.val, q.val with
    | 0, 0 => 1
    | 0, 1 => 0
    | 0, 2 => 2
    | 0, 3 => 3
    | 0, _ => 4
    | 1, 0 => 2
    | 1, 1 => 2
    | 1, 2 => 0
    | 1, 3 => 3
    | 1, _ => 4
    | _, 0 => 3
    | _, 1 => 1
    | _, 2 => 4
    | _, 3 => 0
    | _, _ => 2
/-! ## Compared Main Theorems from `PrimalDualBarrier.lean` -/
theorem shitov_gcd_unreduced :
    Nat.gcd 132112 798768 = 16 ∧ Nat.gcd 132121 798768 = 1 := by
  sorry
theorem cubicEnvelope_sos_identity (x : ℚ) :
    cubicEnvelope x shitovG - shitovConst =
      -(1 / 6) * (x - shitovX0) ^ 2 * (x + 50 / 129) := by
  sorry
theorem cubicEnvelope_le_shitovConst {x : ℚ} (hx : 0 ≤ x) :
    cubicEnvelope x shitovG ≤ shitovConst := by
  sorry
theorem cubicEnvelope_eq_shitovConst_iff {x : ℚ} (hx : 0 ≤ x) :
    cubicEnvelope x shitovG = shitovConst ↔ x = shitovX0 := by
  sorry
theorem lemma3_upper_sos_identity (y z : ℚ) :
    let u := (2 * y - shitovX0) / 4
    lemma3Upper y z - y ^ 2 / 2 = 2 * (z - u) ^ 2 + 2 * (shitovX0 - u) * y := by
  sorry
theorem lemma3_barrier_all_z {y z : ℚ}
    (hy1 : shitovX0 ≤ y) (hy2 : y ≤ shitovG) :
    y ^ 2 / 2 ≤ lemma3Bound y z ∧ (z < shitovX0 → y ^ 2 / 2 < lemma3Bound y z) := by
  sorry
theorem primalS_sum_le_rho (k : ℕ) (hk : 1 ≤ k) :
    ∑ r ∈ Finset.Ico (50 * k) (125 * k), primalS k r ≤ (50 * k : ℚ) := by
  sorry
theorem primalCubicRatio_closed_form (k : ℕ) (hk : 1 ≤ k) :
    primalCubicRatio k =
      shitovConst + (49575 * (k : ℚ) ^ 2 - 1101 * (k : ℚ) + 6) /
        (12 * (258 * (k : ℚ)) ^ 3) := by
  sorry
theorem primalCubicRatio_k20 :
    primalCubicRatio 20 = 45449829331 / 274776192000 ∧
      (8256 : ℚ) / 49923 < primalCubicRatio 20 ∧
      shitovConst < primalCubicRatio 20 := by
  sorry
theorem primalCubicRatio_approaches_shitovConst :
    (∀ k : ℕ, 1 ≤ k → shitovConst < primalCubicRatio k) ∧
    (∀ ε : ℚ, 0 < ε → ∃ k : ℕ, 1 ≤ k ∧ primalCubicRatio k < shitovConst + ε) := by
  sorry
/-! ## Compared Main Theorems from `ThreeRegimeQuadratic.lean` -/
theorem floor_as24ClosedRat (n : ℕ) :
    ⌊as24ClosedRat n⌋ = (as24ClosedPoly n : ℤ) := by
  sorry
theorem as24_crossover_158_159 :
    as24ClosedPoly 158 = 657361 ∧ pinFrankl 158 = 657358 ∧
    as24ClosedPoly 159 = 669889 ∧ pinFrankl 159 = 669919 := by
  sorry
theorem as24_small_ge_pinFrankl (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 158) :
    pinFrankl n ≤ as24ClosedPoly n := by
  sorry
theorem as24_lt_pinFrankl_ge_159 (n : ℕ) (hn : 159 ≤ n) :
    as24ClosedPoly n < pinFrankl n := by
  sorry
theorem three_regime_crossover_1101 :
    pinFrankl 1100 ≤ threeRegimeClosedPoly 1100 ∧
    ∀ n : ℕ, 1101 ≤ n → threeRegimeClosedPoly n < pinFrankl n := by
  sorry
theorem szykula_crossover_724 :
    pinFrankl 723 ≤ szykulaPoly 723 ∧
    ∀ n : ℕ, 724 ≤ n → szykulaPoly n < pinFrankl n := by
  sorry
theorem as24_theorem_1_2_sinkfree_ge_159 {n : ℕ} (P : SinkFreeCorankProfile n) (hn : 159 ≤ n) :
    P.totalReset ≤ as24ClosedPoly n := by
  sorry
theorem rystsov_le_as24ClosedPoly (n : ℕ) (hn : 2 ≤ n) :
    n * (n - 1) / 2 ≤ as24ClosedPoly n := by
  sorry
theorem as24_theorem_1_2_all_n :
    (∀ n : ℕ, 1 ≤ n → n ≤ 158 → pinFrankl n ≤ as24ClosedPoly n) ∧
    (∀ n : ℕ, 2 ≤ n → n * (n - 1) / 2 ≤ as24ClosedPoly n) ∧
    (∀ (n : ℕ) (P : SinkFreeCorankProfile n), 159 ≤ n → P.totalReset ≤ as24ClosedPoly n) ∧
    (∀ n : ℕ, 159 ≤ n → as24ClosedPoly n < pinFrankl n) := by
  sorry
theorem as24_refute_one_sixth_at_1000 :
    (125 * 1000) / 258 = 484 ∧
    ⌊dualUpperBound 1000 200 200 484⌋ = 165566213 ∧
    oneSixthPoly 1000 = 165561374 ∧
    (oneSixthPoly 1000 : ℤ) < ⌊dualUpperBound 1000 200 200 484⌋ := by
  sorry
/-! ## Compared Main Theorems from `RREFAndPowerOfTwo.lean` -/
theorem exists_pivot_coords {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (P : Finset (Fin n)) (hP : LinearIndependent ℚ (fun i : P => coordEval V i.1)) :
    ∃ I : Finset (Fin n), P ⊆ I ∧ I.card = Module.finrank ℚ V ∧
      Function.Injective (restrictCoords V I) := by
  sorry
theorem card_zeroOne_in_submodule_le {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (X : Finset (Fin n → ℚ))
    (hXV : ∀ v ∈ X, v ∈ V) (hX01 : ∀ v ∈ X, IsZeroOne v) :
    X.card ≤ 2 ^ Module.finrank ℚ V := by
  sorry
theorem card_nonzero_zeroOne_in_submodule_le {n : ℕ} (V : Submodule ℚ (Fin n → ℚ))
    (X : Finset (Fin n → ℚ))
    (hXV : ∀ v ∈ X, v ∈ V) (hX01 : ∀ v ∈ X, IsZeroOne v) (hXne0 : ∀ v ∈ X, v ≠ 0) :
    X.card ≤ 2 ^ Module.finrank ℚ V - 1 := by
  sorry
theorem cor2A_dim_norm0_ge {n : ℕ} (hn : 1 ≤ n)
    (ℱ : Finset (Finset (Fin n)))
    (hℱ : ∀ S ∈ ℱ, S.Nonempty ∧ S ≠ Finset.univ) :
    Nat.log 2 (ℱ.card + 1) ≤
      Module.finrank ℚ
        (Submodule.span ℚ ((insert (onesVec n) (ℱ.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
          ⊓ zeroSumSubspace n : Submodule ℚ (Fin n → ℚ)) := by
  sorry
theorem cor2B_dim_zeroAt_ge {n : ℕ} (q : Fin n)
    (ℱ : Finset (Finset (Fin n))) (hℱne : ℱ.Nonempty) (hq : ∀ S ∈ ℱ, q ∈ S) :
    Nat.clog 2 ℱ.card ≤
      Module.finrank ℚ
        (Submodule.span ℚ ((ℱ.image charVec : Finset (Fin n → ℚ)) : Set (Fin n → ℚ))
          ⊓ zeroAtSubspace q : Submodule ℚ (Fin n → ℚ)) := by
  sorry
theorem pow2_distinct_sizes_sum (m : ℕ) (hm : 2 ≤ m) :
    ∑ s ∈ Finset.Ico 2 (2 ^ m), s = (2 ^ (m - 1) - 1) * 2 ^ m + (2 ^ (m - 1) - 1) ∧
    (2 ^ (m - 1) - 1) * 2 ^ m < ∑ s ∈ Finset.Ico 2 (2 ^ m), s := by
  sorry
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
  sorry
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
  sorry
theorem eulerianBound_eq_sum (n : ℕ) (hn : 3 ≤ n) :
    1 + ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) = eulerianBound n := by
  sorry
theorem avoidingBound_eq_sum (n : ℕ) (hn : 4 ≤ n) :
    2 + (n - 1) + ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) = avoidingBound n := by
  sorry
theorem eulerianBound_lt_kari (n : ℕ) (hn : 5 ≤ n) :
    eulerianBound n < (n - 1) * (n - 2) + 1 := by
  sorry
theorem avoidingBound_lt_szykula (n : ℕ) (hn : 5 ≤ n) :
    avoidingBound n < (n - 1) * (n - 2) + 2 := by
  sorry
theorem eulerianBoundPow2_values :
    eulerianBound 4 = 7 ∧ eulerianBoundPow2 4 = 6 ∧
    eulerianBound 8 = 39 ∧ eulerianBoundPow2 8 = 38 ∧
    eulerianBound 16 = 191 ∧ eulerianBoundPow2 16 = 190 ∧
    eulerianBound 32 = 863 ∧ eulerianBoundPow2 32 = 862 := by
  sorry
/-! ## Compared Main Theorems from `AutomatonBounds.lean` -/
theorem isPseudoEulerian_of_isEulerian {Q α : Type*} [Fintype Q] [Fintype α] [Nonempty α]
    [DecidableEq Q] (A : DFA Q α) (h : IsEulerian A) : IsPseudoEulerian A := by
  sorry
theorem pseudo_eulerian_reset_threshold_le {n : ℕ} {α : Type*} [Fintype α]
    (hn : 3 ≤ n) (A : DFA (Fin n) α)
    (hpe : IsPseudoEulerian A) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (eulerianBoundPow2 n) := by
  sorry
theorem eulerian_reset_threshold_le {n : ℕ} {α : Type*} [Fintype α] [Nonempty α]
    (hn : 3 ≤ n) (A : DFA (Fin n) α) (heul : IsEulerian A) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (eulerianBoundPow2 n) := by
  sorry
theorem strongly_connected_avoiding_threshold_le {n : ℕ} {α : Type*}
    (hn : 4 ≤ n) (A : DFA (Fin n) α)
    (hsc : IsStronglyConnected A) (hsync : IsSynchronizing A) (q : Fin n) :
    HasAvoidingThresholdAtMost A q (avoidingBound n) := by
  sorry
/-! ## Compared Main Theorems from `Basic.lean` -/
theorem cerny_upper_bound (n : ℕ) (hn : 2 ≤ n) :
    HasResetThresholdAtMost (CernyDFA n hn) ((n - 1) ^ 2) := by
  sorry
theorem wielandt_upper_bound (n : ℕ) (hn : 3 ≤ n) :
    HasResetThresholdAtMost (WielandtDFA n hn) (n ^ 2 - 3 * n + 3) := by
  sorry
theorem rystsov_sink_reset_threshold_le {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (z : Q) (hz : IsSinkState A z) (hsync : IsSynchronizing A)
    (hn : 2 ≤ Fintype.card Q) :
    HasResetThresholdAtMost A (Fintype.card Q * (Fintype.card Q - 1) / 2) := by
  sorry
theorem rystsovSinkDFA_exact_rt (n : ℕ) (hn : 2 ≤ n) :
    HasExactResetThreshold (RystsovSinkDFA n hn) (n * (n - 1) / 2) := by
  sorry
/-! ## Compared Main Theorems from `CernyWielandtLaws.lean` -/
theorem cmaxCerny_two (n : ℕ) (hn : 2 ≤ n) :
    cmaxCerny n 2 = n * (n - 1) / 2 := by
  sorry
theorem cmaxCerny_sub_cmaxWielandt (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    cmaxCerny n k = cmaxWielandt n k + (n / k - 1) := by
  sorry
theorem cerny_ext_exact (n : ℕ) (hn : 2 ≤ n) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    (∀ S : Finset (Fin n), S.card = s →
      ∃ w : List Bool, w.length ≤ n ∧ IsExtWord (CernyDFA n hn) S w) ∧
    (∃ w : List Bool, w.length = n ∧ IsExtWord (CernyDFA n hn) (prefixSubset n s) w) ∧
    (∀ w : List Bool, IsExtWord (CernyDFA n hn) (prefixSubset n s) w → n ≤ w.length) := by
  sorry
theorem wielandt_ext_exact (n : ℕ) (hn : 3 ≤ n) (s : ℕ) (hs1 : 1 ≤ s) (hsn : s < n) :
    (∀ S : Finset (Fin n), S.card = s →
      ∃ w : List Bool, w.length ≤ n ∧ IsExtWord (WielandtDFA n hn) S w) ∧
    (∃ w : List Bool, w.length = n ∧ IsExtWord (WielandtDFA n hn) (prefixSubset n s) w) ∧
    (∀ w : List Bool, IsExtWord (WielandtDFA n hn) (prefixSubset n s) w → n ≤ w.length) := by
  sorry
theorem wielandt_avoiding_exact (n : ℕ) (hn : 3 ≤ n) (s : Fin n) :
    HasExactAvoidingThreshold (WielandtDFA n hn) s (s.val + 1) := by
  sorry
theorem frobeniusNotInSemigroup (n : ℕ) (hn : 3 ≤ n) :
    ∀ u v : ℕ, u * (n - 1) + v * n ≠ n ^ 2 - 3 * n + 1 := by
  sorry
theorem wielandt_exact_rt (n : ℕ) (hn : 3 ≤ n) :
    HasExactResetThreshold (WielandtDFA n hn) (n ^ 2 - 3 * n + 3) := by
  sorry
theorem cerny_cmax_exact (n k : ℕ) (hn : 2 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (∀ S : Finset (Fin n), S.card = k →
      ∃ w : List Bool, w.length ≤ cmaxCerny n k ∧ IsCompWord (CernyDFA n hn) S w) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ w : List Bool, IsCompWord (CernyDFA n hn) S w → cmaxCerny n k ≤ w.length) := by
  sorry
theorem wielandt_cmax_exact (n k : ℕ) (hn : 3 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (∀ S : Finset (Fin n), S.card = k →
      ∃ w : List Bool, w.length ≤ cmaxWielandt n k ∧ IsCompWord (WielandtDFA n hn) S w) ∧
    (∃ S : Finset (Fin n), S.card = k ∧
      ∀ w : List Bool, IsCompWord (WielandtDFA n hn) S w → cmaxWielandt n k ≤ w.length) := by
  sorry
theorem cerny_rank_wall_barrier (n : ℕ) (hn : 4 ≤ n) :
    (n - 1) ^ 2 < ∑ k ∈ Finset.Icc 2 n, cmaxCerny n k := by
  sorry
/-! ## Compared Main Theorems from `ExtremalWitnesses.lean` -/
theorem eul4Witness1_isEulerian : IsEulerian eul4Witness1 := by
  sorry
theorem eul4Witness1_exact_rt : HasExactResetThreshold eul4Witness1 5 := by
  sorry
theorem eul4Witness2_isEulerian : IsEulerian eul4Witness2 := by
  sorry
theorem eul4Witness2_exact_rt : HasExactResetThreshold eul4Witness2 5 := by
  sorry
theorem tern3AvoidWitness_exact_at_and_rt :
    HasExactAvoidingThreshold tern3AvoidWitness 0 4 ∧
    HasExactResetThreshold tern3AvoidWitness 3 := by
  sorry
theorem eul6Witness_isEulerian : IsEulerian eul6Witness := by
  sorry
theorem eul6Witness_exact_rt : HasExactResetThreshold eul6Witness 14 := by
  sorry
theorem martyugin7Witness_isEulerian : IsEulerian martyugin7Witness := by
  sorry
theorem martyugin7Witness_exact_rt : HasExactResetThreshold martyugin7Witness 22 := by
  sorry
theorem sink5Witness_sink_and_exact_rt :
    IsSinkState sink5Witness 0 ∧ HasExactResetThreshold sink5Witness 9 := by
  sorry
theorem sink6Witness_sink_and_exact_rt :
    IsSinkState sink6Witness 0 ∧ HasExactResetThreshold sink6Witness 13 := by
  sorry
/-! ## Compared Main Theorems from `KariCorank.lean` -/
theorem kari6_corank4_threshold_eq_17 :
    HasExactRankThreshold kari6DFA 2 17 := by
  sorry
theorem kari6_exact_rt :
    HasExactResetThreshold kari6DFA 25 := by
  sorry
theorem kari6_corank_profile :
    HasExactRankThreshold kari6DFA 6 0 ∧
    HasExactRankThreshold kari6DFA 5 1 ∧
    HasExactRankThreshold kari6DFA 4 4 ∧
    HasExactRankThreshold kari6DFA 3 9 ∧
    HasExactRankThreshold kari6DFA 2 17 ∧
    HasExactRankThreshold kari6DFA 1 25 := by
  sorry
/-! ## Compared Main Theorems from `Sink5Bound.lean` -/
theorem binary_sink2_max_reset_threshold_eq_1 :
    (∀ (A : DFA (Fin 2) Bool) (z : Fin 2),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 1) ∧
    (∃ (A : DFA (Fin 2) Bool) (z : Fin 2),
      IsSinkState A z ∧ HasExactResetThreshold A 1) := by
  sorry
theorem binary_sink3_max_reset_threshold_eq_3 :
    (∀ (A : DFA (Fin 3) Bool) (z : Fin 3),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 3) ∧
    (∃ (A : DFA (Fin 3) Bool) (z : Fin 3),
      IsSinkState A z ∧ HasExactResetThreshold A 3) := by
  sorry
theorem binary_sink4_max_reset_threshold_eq_6 :
    (∀ (A : DFA (Fin 4) Bool) (z : Fin 4),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 6) ∧
    (∃ (A : DFA (Fin 4) Bool) (z : Fin 4),
      IsSinkState A z ∧ HasExactResetThreshold A 6) := by
  sorry
theorem binary_sink5_reset_threshold_le_9 (A : DFA (Fin 5) Bool) (z : Fin 5)
    (hz : IsSinkState A z) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A 9 := by
  sorry
theorem binary_sink5_max_reset_threshold_eq_9 :
    (∀ (A : DFA (Fin 5) Bool) (z : Fin 5),
      IsSinkState A z → IsSynchronizing A → HasResetThresholdAtMost A 9) ∧
    (∃ (A : DFA (Fin 5) Bool) (z : Fin 5),
      IsSinkState A z ∧ HasExactResetThreshold A 9) := by
  sorry
/-! ## Compared Main Theorems from `SinkFreeDFABridge.lean` -/
theorem szykula_lemma2 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (S T : Finset Q) (hTne : T.Nonempty) (hTS : T ⊂ S)
    (havoid : ∃ w : List α, ¬ (T ⊆ imgSet A w S)) :
    ∃ w' : List α, w'.length ≤ Fintype.card Q - T.card ∧
      (¬ (T ⊆ imgSet A w' S) ∨ IsCompWord A S w') := by
  sorry
theorem pin_frankl_dfa_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) (hPin : PinRank3Bound A) :
    HasResetThresholdAtMost A (pinFrankl (Fintype.card Q)) := by
  sorry
theorem as24_sinkfree_dfa_bound_ge_159 {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 159 ≤ Fintype.card Q)
    (hsync : IsSynchronizing A) (hsf : IsSinkFree A)
    (hFrankl : FranklSubsetCompBound A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  sorry
theorem as24_dfa_bound_all_n {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A)
    (hFrankl : FranklSubsetCompBound A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  sorry
/-! ## Compared Main Theorems from `FranklBound.lean` -/
theorem frankl_subset_comp_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    FranklSubsetCompBound A := by
  sorry
theorem as24_sinkfree_dfa_bound_ge_159_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 159 ≤ Fintype.card Q)
    (hsync : IsSynchronizing A) (hsf : IsSinkFree A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  sorry
theorem as24_dfa_bound_all_n_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q)) := by
  sorry
/-! ## Compared Main Theorems from `PinRank3.lean` -/
theorem pin_rank3_bound {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hsync : IsSynchronizing A) :
    PinRank3Bound A := by
  sorry
theorem pin_frankl_dfa_bound_unconditional {Q α : Type*} [Fintype Q] [DecidableEq Q]
    (A : DFA Q α) (hn : 1 ≤ Fintype.card Q) (hsync : IsSynchronizing A) :
    HasResetThresholdAtMost A (pinFrankl (Fintype.card Q)) := by
  sorry
/-! ## Compared Main Theorems from `SmallProfiles.lean` -/
theorem b3_full_profile :
    HasExactResetThreshold b3DFA 4 ∧
    (HasExactRankThreshold b3DFA 3 0 ∧ HasExactRankThreshold b3DFA 2 1 ∧
      HasExactRankThreshold b3DFA 1 4) ∧
    (HasExactCompThreshold b3DFA 2 3 ∧ HasExactCompThreshold b3DFA 3 1) ∧
    (HasExactExtThreshold b3DFA 1 2 ∧ HasExactExtThreshold b3DFA 2 3) ∧
    (HasExactAvoidingThreshold b3DFA 0 3 ∧ HasExactAvoidingThreshold b3DFA 1 2 ∧
      HasExactAvoidingThreshold b3DFA 2 1) := by
  sorry
theorem t31_full_profile :
    HasExactResetThreshold t31DFA 4 ∧
    (HasExactRankThreshold t31DFA 3 0 ∧ HasExactRankThreshold t31DFA 2 1 ∧
      HasExactRankThreshold t31DFA 1 4) ∧
    (HasExactCompThreshold t31DFA 2 3 ∧ HasExactCompThreshold t31DFA 3 1) ∧
    (HasExactExtThreshold t31DFA 1 2 ∧ HasExactExtThreshold t31DFA 2 3) ∧
    (HasExactAvoidingThreshold t31DFA 0 2 ∧ HasExactAvoidingThreshold t31DFA 1 1 ∧
      HasExactAvoidingThreshold t31DFA 2 3) := by
  sorry
theorem t32_full_profile :
    HasExactResetThreshold t32DFA 4 ∧
    (HasExactRankThreshold t32DFA 3 0 ∧ HasExactRankThreshold t32DFA 2 1 ∧
      HasExactRankThreshold t32DFA 1 4) ∧
    (HasExactCompThreshold t32DFA 2 3 ∧ HasExactCompThreshold t32DFA 3 1) ∧
    (HasExactExtThreshold t32DFA 1 3 ∧ HasExactExtThreshold t32DFA 2 3) ∧
    (HasExactAvoidingThreshold t32DFA 0 3 ∧ HasExactAvoidingThreshold t32DFA 1 2 ∧
      HasExactAvoidingThreshold t32DFA 2 1) := by
  sorry
theorem cpr4_full_profile :
    HasExactResetThreshold cpr4DFA 9 ∧
    (HasExactRankThreshold cpr4DFA 4 0 ∧ HasExactRankThreshold cpr4DFA 3 1 ∧
      HasExactRankThreshold cpr4DFA 2 4 ∧ HasExactRankThreshold cpr4DFA 1 9) ∧
    (HasExactCompThreshold cpr4DFA 2 6 ∧ HasExactCompThreshold cpr4DFA 3 3 ∧
      HasExactCompThreshold cpr4DFA 4 1) ∧
    (HasExactExtThreshold cpr4DFA 1 4 ∧ HasExactExtThreshold cpr4DFA 2 4 ∧
      HasExactExtThreshold cpr4DFA 3 6) ∧
    (HasExactAvoidingThreshold cpr4DFA 0 6 ∧ HasExactAvoidingThreshold cpr4DFA 1 2 ∧
      HasExactAvoidingThreshold cpr4DFA 2 3 ∧ HasExactAvoidingThreshold cpr4DFA 3 1) := by
  sorry
theorem t41_full_profile :
    HasExactResetThreshold t41DFA 9 ∧
    (HasExactRankThreshold t41DFA 4 0 ∧ HasExactRankThreshold t41DFA 3 1 ∧
      HasExactRankThreshold t41DFA 2 4 ∧ HasExactRankThreshold t41DFA 1 9) ∧
    (HasExactCompThreshold t41DFA 2 6 ∧ HasExactCompThreshold t41DFA 3 3 ∧
      HasExactCompThreshold t41DFA 4 1) ∧
    (HasExactExtThreshold t41DFA 1 3 ∧ HasExactExtThreshold t41DFA 2 4 ∧
      HasExactExtThreshold t41DFA 3 6) ∧
    (HasExactAvoidingThreshold t41DFA 0 3 ∧ HasExactAvoidingThreshold t41DFA 1 6 ∧
      HasExactAvoidingThreshold t41DFA 2 2 ∧ HasExactAvoidingThreshold t41DFA 3 1) := by
  sorry
theorem t42_full_profile :
    HasExactResetThreshold t42DFA 9 ∧
    (HasExactRankThreshold t42DFA 4 0 ∧ HasExactRankThreshold t42DFA 3 1 ∧
      HasExactRankThreshold t42DFA 2 4 ∧ HasExactRankThreshold t42DFA 1 9) ∧
    (HasExactCompThreshold t42DFA 2 6 ∧ HasExactCompThreshold t42DFA 3 3 ∧
      HasExactCompThreshold t42DFA 4 1) ∧
    (HasExactExtThreshold t42DFA 1 3 ∧ HasExactExtThreshold t42DFA 2 4 ∧
      HasExactExtThreshold t42DFA 3 4) ∧
    (HasExactAvoidingThreshold t42DFA 0 4 ∧ HasExactAvoidingThreshold t42DFA 1 1 ∧
      HasExactAvoidingThreshold t42DFA 2 3 ∧ HasExactAvoidingThreshold t42DFA 3 2) := by
  sorry
theorem roman5_full_profile :
    HasExactResetThreshold roman5DFA 16 ∧
    (HasExactRankThreshold roman5DFA 5 0 ∧ HasExactRankThreshold roman5DFA 4 1 ∧
      HasExactRankThreshold roman5DFA 3 4 ∧ HasExactRankThreshold roman5DFA 2 9 ∧
      HasExactRankThreshold roman5DFA 1 16) ∧
    (HasExactCompThreshold roman5DFA 2 9 ∧ HasExactCompThreshold roman5DFA 3 6 ∧
      HasExactCompThreshold roman5DFA 4 3 ∧ HasExactCompThreshold roman5DFA 5 1) ∧
    (HasExactExtThreshold roman5DFA 1 3 ∧ HasExactExtThreshold roman5DFA 2 4 ∧
      HasExactExtThreshold roman5DFA 3 7 ∧ HasExactExtThreshold roman5DFA 4 7) ∧
    (HasExactAvoidingThreshold roman5DFA 0 2 ∧ HasExactAvoidingThreshold roman5DFA 1 1 ∧
      HasExactAvoidingThreshold roman5DFA 2 6 ∧ HasExactAvoidingThreshold roman5DFA 3 3 ∧
      HasExactAvoidingThreshold roman5DFA 4 7) := by
  sorry
theorem kari6_comp_ext_avoid_profile :
    (HasExactCompThreshold kari6DFA 2 11 ∧ HasExactCompThreshold kari6DFA 3 8 ∧
      HasExactCompThreshold kari6DFA 4 6 ∧ HasExactCompThreshold kari6DFA 5 3 ∧
      HasExactCompThreshold kari6DFA 6 1) ∧
    (HasExactExtThreshold kari6DFA 1 4 ∧ HasExactExtThreshold kari6DFA 2 4 ∧
      HasExactExtThreshold kari6DFA 3 7 ∧ HasExactExtThreshold kari6DFA 4 8 ∧
      HasExactExtThreshold kari6DFA 5 8) ∧
    (HasExactAvoidingThreshold kari6DFA 0 7 ∧ HasExactAvoidingThreshold kari6DFA 1 8 ∧
      HasExactAvoidingThreshold kari6DFA 2 6 ∧ HasExactAvoidingThreshold kari6DFA 3 3 ∧
      HasExactAvoidingThreshold kari6DFA 4 1 ∧ HasExactAvoidingThreshold kari6DFA 5 2) := by
  sorry
end CernyAutomata
