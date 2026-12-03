# Canonical Informal Statements and Claim Ledger: `CernyAutomata` (`cerny-synchronizing-automata`)

This document states the exact informal mathematics formalized and compared in
`Challenge.lean` / `Solution.lean` / `comparator.json` for *Explicit Finite-State Bounds,
Linear-Algebraic Parity Sharpenings, and Exact Compression Laws for Synchronizing Automata*
(`86` compared theorems backed by `348` audited public declarations in `CernyAutomata/Verify.lean`
across `28` `.lean` files, `16,342` lines total — `12` barrel-imported library modules `Defs.lean` [`80`],
`Basic.lean` [`51`], `PrimalDualBarrier.lean` [`22`], `ThreeRegimeQuadratic.lean` [`47`],
`RREFAndPowerOfTwo.lean` [`25`], `AutomatonBounds.lean` [`4`], `CernyWielandtLaws.lean` [`52`],
`ExtremalWitnesses.lean` [`39`], `KariCorank.lean` [`11`], `Sink5Bound.lean` [`5`],
`SinkFreeDFABridge.lean` [`4`], and `SmallProfiles.lean` [`8`], backed by `11`
zero-Mathlib kernel certificate modules `Sink5CertCore.lean`, `Sink5CertS0.lean`–`Sink5CertS8.lean`,
and `SmallProfilesCore.lean`, plus `CernyAutomata.lean`, `Sanity.lean`, `Verify.lean`, `Challenge.lean`,
and `Solution.lean`; `81` frozen public packet definitions/structures/instances [`80` named
`def`/`structure` declarations plus the `Decidable (isPow2Ge4 n)` instance `instDecidableIsPow2Ge4`];
`215` Sanity declarations in `CernyAutomata/Sanity.lean` [`49` non-vacuity witnesses matching all
`50/50` kernel binder-bearing compared theorems, `86` positive tests covering all `80/80` affirmative
definition tests plus `6` helper lemmas, and `80` negative definition tests covering all `80/80`
named public definitions/structures, with `36/86` compared theorems kernel binder-free]; `0` `sorry`
in the proof library, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`
only), together with the explicit trust boundary separating
pure-kernel Lean 4 theorems (including unconditional Szykuła 2018 Lemma 2, the de-bundled DFA-to-profile
bridge proving `as24_dfa_bound_all_n` conditional solely on atomic Frankl 1982 for all `n ≥ 1`,
all eight sporadic extremal DFA profiles for `n = 3..6`, and the universal binary sink maxima
`1, 3, 6, 9` for `n = 2, 3, 4, 5`) from the narrowed outside-Lean barriers (`E1`–`E5`) in
`../BARRIERS.md`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

---

## 1. Core Definitions (All 81 Frozen Public Declarations in `Challenge.lean`)

### 1.1. Automata, Synchronization, Avoiding, Compression, Extension, Sinks, & Classical Families (`Basic`, 18 declarations)

- **`DFA (Q α : Type*) : Type*`**: Complete deterministic finite automaton structure with single field `δ : Q → α → Q`.
- **`evalWord {Q α : Type*} (A : DFA Q α) (q : Q) (w : List α) : Q`**: Iterated transition `w.foldl A.δ q`.
- **`imgSet {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (w : List α) (S : Finset Q) : Finset Q`**: Forward image `S.image (fun q => evalWord A q w)`.
- **`preimgSet {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) (S : Finset Q) : Finset Q`**: Preimage `Finset.univ.filter (fun q => evalWord A q w ∈ S)`.
- **`IsSyncWord {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (w : List α) : Prop`**: `(imgSet A w Finset.univ).card = 1`.
- **`IsSynchronizing {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop`**: `∃ w : List α, IsSyncWord A w`.
- **`HasResetThresholdAtMost {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (k : ℕ) : Prop`**: `∃ w : List α, w.length ≤ k ∧ IsSyncWord A w`.
- **`HasExactResetThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (k : ℕ) : Prop`**: `(∃ w : List α, w.length = k ∧ IsSyncWord A w) ∧ (∀ w : List α, IsSyncWord A w → k ≤ w.length)`.
- **`IsAvoidWord {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (q : Q) (w : List α) : Prop`**: `q ∉ imgSet A w Finset.univ`.
- **`HasExactAvoidingThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (q : Q) (k : ℕ) : Prop`**: `(∃ w : List α, w.length = k ∧ IsAvoidWord A q w) ∧ (∀ w : List α, IsAvoidWord A q w → k ≤ w.length)`.
- **`HasExactRankThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (r k : ℕ) : Prop`**: `(∃ w : List α, w.length = k ∧ (imgSet A w Finset.univ).card ≤ r) ∧ (∀ w : List α, (imgSet A w Finset.univ).card ≤ r → k ≤ w.length)`.
- **`IsCompWord {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) : Prop`**: `(imgSet A w S).card < S.card`.
- **`IsExtWord {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (S : Finset Q) (w : List α) : Prop`**: `S.card < (preimgSet A w S).card`.
- **`IsSinkState {Q α : Type*} (A : DFA Q α) (z : Q) : Prop`**: `∀ a : α, A.δ z a = z`.
- **`IsEulerian {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q] (A : DFA Q α) : Prop`**: `∀ q : Q, (∑ a : α, (Finset.univ.filter (fun p => A.δ p a = q)).card) = Fintype.card α`.
- **`CernyDFA (n : ℕ) (hn : 2 ≤ n) : DFA (Fin n) Bool`**: Classical $n$-state Černý automaton where `false` sends `0 ↦ 1` and fixes all `q.val ≠ 0`, and `true` sends `q ↦ (q.val + 1) % n`.
- **`WielandtDFA (n : ℕ) (hn : 3 ≤ n) : DFA (Fin n) Bool`**: Classical $n$-state Wielandt automaton where `false` sends `q ↦ q + 1` for `q.val + 1 < n` and `n - 1 ↦ 1`, and `true` sends `q ↦ (q.val + 1) % n`.
- **`RystsovSinkDFA (n : ℕ) (hn : 2 ≤ n) : DFA (Fin n) (Fin (n - 1))`**: Rystsov's $(n - 1)$-letter sink automaton on `Fin n` where letter `0` maps `1 ↦ 0` and fixes all other states, and each letter `a` with `1 ≤ a.val < n - 1` swaps `a.val ↔ a.val + 1` and fixes all other states.

### 1.2. Shitov Primal–Dual SOS Barrier Constants & Finite-`n` Primal Family (`PrimalDualBarrier`, 12 declarations)

- **`shitovConst : ℚ`**: `8257 / 49923`.
- **`shitovG : ℚ`**: `125 / 258`.
- **`shitovX0 : ℚ`**: `25 / 129`.
- **`shitovH : ℚ`**: `shitovG * (1 / 2 - shitovG)`.
- **`cubicEnvelope (x g : ℚ) : ℚ`**: With `h := g * (1 / 2 - g)`, returns `7 / 48 + g ^ 3 / 6 - h * g / 2 - x ^ 3 / 6 + 5 * h * x / 2`.
- **`primalLam (z : ℚ) : ℚ`**: `2 * shitovX0 * z` if `z < shitovX0 / 4`, else `2 * z ^ 2 + shitovX0 * z + shitovX0 ^ 2 / 8`.
- **`lemma3Upper (y z : ℚ) : ℚ`**: `2 * z ^ 2 + shitovX0 * z + shitovX0 ^ 2 / 8 + 2 * (shitovX0 - z) * y`.
- **`lemma3Bound (y z : ℚ) : ℚ`**: `primalLam z + 2 * (shitovX0 - z) * y`.
- **`primalS (k r : ℕ) : ℚ`**: `((50 * k : ℚ) + 1) / 4` if `r = 50 * k`; `1 / 2 - 1 / (4 * (r : ℚ))` if `50 * k < r ∧ r < 125 * k`; `0` otherwise.
- **`primalPrefixTS (k r : ℕ) : ℚ`**: `∑ t ∈ Finset.Icc (50 * k) r, (t : ℚ) * primalS k t`.
- **`primalPhi (k : ℕ) : ℚ`**: `∑ r ∈ Finset.Icc (50 * k) (129 * k), min ((r : ℚ) ^ 2 / 4) (primalPrefixTS k r)`.
- **`primalCubicRatio (k : ℕ) : ℚ`**: `7 / 48 + 2 * primalPhi k / (258 * (k : ℚ)) ^ 3`.

### 1.3. Closed-Form Cubic Ceilings, Harmonic Sum, Telescoping Dual, & `SinkFreeCorankProfile` (`ThreeRegimeQuadratic`, 10 declarations)

- **`pinFrankl (n : ℕ) : ℕ`**: `(n - 1) ^ 2` if `n ≤ 3`, else `(n ^ 3 - n) / 6 - 1`.
- **`as24ClosedRat (n : ℕ) : ℚ`**: `shitovConst * (n : ℚ) ^ 3 + (1 / 5 : ℚ) * (n : ℚ) ^ 2`.
- **`as24ClosedPoly (n : ℕ) : ℕ`**: `(41285 * n ^ 3 + 49923 * n ^ 2) / 249615`.
- **`threeRegimeClosedPoly (n : ℕ) : ℕ`**: `(41285 * n ^ 3 + 349461 * n ^ 2) / 249615`.
- **`szykulaPoly (n : ℕ) : ℕ`**: `(85059 * n ^ 3 + 90024 * n ^ 2 + 196504 * n - 10648) / 511104`.
- **`oneSixthPoly (n : ℕ) : ℕ`**: `(49542 * n ^ 3 + 49923 * n ^ 2) / 299538`.
- **`harmonicSum (β γ : ℕ) : ℚ`**: `∑ r ∈ Finset.Ico β γ, (1 : ℚ) / ((r : ℚ) + 1)`.
- **`dualUpperBound (n ρ β γ : ℕ) : ℚ`**: With `m := (n - 1) / 2` and `K : ℚ := (γ * (m - γ + 1) : ℕ)`, returns `1 + (2 * K + 2 * (γ : ℚ)) * ((ρ : ℚ) - 1) + ((n : ℚ) ^ 3 - (n : ℚ)) / 6 - (ρ : ℚ) * ((ρ : ℚ) + 1) * ((ρ : ℚ) + 2) / 6 - (K / 2 * ((γ : ℚ) - (β : ℚ)) - K * harmonicSum β γ) - ((m : ℚ) * ((m : ℚ) ^ 2 - 1) - (γ : ℚ) * ((γ : ℚ) - 1) * ((γ : ℚ) - 2)) / 6`.
- **`SinkFreeCorankProfile (n : ℕ) : Type`**: Intermediate structure encapsulating a corank-gap sequence `δ : ℕ → ℕ` with `δ_zero : δ 0 = 1`, `δ_frankl : ∀ j : ℕ, j < n - 1 → δ j ≤ (j + 1) * (j + 2) / 2`, and the derived parity-bin inequality `avoid_or_compress` stating that whenever `ρ ∈ [1, (n - 1)/2]` is minimal with `2 * ((n - 1) / 2) < δ ρ`, every `r ∈ [ρ, (n - 1)/2]` satisfies `δ r ≤ 1 + 2 * r + 2 * ∑ t ∈ Finset.Icc 1 r, t * ((Finset.Ico 1 ρ).filter (fun j => 2 * t - 1 ≤ δ j ∧ δ j ≤ 2 * t)).card`. (Constructed in `SinkFreeDFABridge.lean` from any synchronizing sink-free DFA with `2 ≤ Fintype.card Q` satisfying `FranklSubsetCompBound A`.)
- **`SinkFreeCorankProfile.totalReset {n : ℕ} (P : SinkFreeCorankProfile n) : ℕ`**: `∑ j ∈ Finset.range (n - 1), P.δ j`.

### 1.4. `ℚ`-Linear Algebra, `C_5` Collision Subsets, & Closed-Form `log₂` Bounds (`RREFAndPowerOfTwo`, 15 declarations)

- **`charVec {n : ℕ} (S : Finset (Fin n)) : Fin n → ℚ`**: Indicator vector `fun i => if i ∈ S then 1 else 0`.
- **`onesVec (n : ℕ) : Fin n → ℚ`**: All-ones vector `fun _ => 1`.
- **`IsZeroOne {n : ℕ} (v : Fin n → ℚ) : Prop`**: `∀ i : Fin n, v i = 0 ∨ v i = 1`.
- **`sumFunctional (n : ℕ) : (Fin n → ℚ) →ₗ[ℚ] ℚ`**: Coordinate-sum linear functional `v ↦ ∑ i : Fin n, v i`.
- **`zeroSumSubspace (n : ℕ) : Submodule ℚ (Fin n → ℚ)`**: `LinearMap.ker (sumFunctional n)`.
- **`zeroAtSubspace {n : ℕ} (q : Fin n) : Submodule ℚ (Fin n → ℚ)`**: `LinearMap.ker (LinearMap.proj q : (Fin n → ℚ) →ₗ[ℚ] ℚ)`.
- **`coordEval {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (i : Fin n) : Module.Dual ℚ V`**: Dual functional `v ↦ v.1 i`.
- **`restrictCoords {n : ℕ} (V : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n)) : V →ₗ[ℚ] (I → ℚ)`**: Coordinate restriction `v ↦ (fun i => v.1 i.1)`.
- **`c5CollisionS1 : Finset (Fin 5)`**: `{0, 1, 2, 3}`.
- **`c5CollisionS2 : Finset (Fin 5)`**: `{1, 2, 3}`.
- **`eulerianBound (n : ℕ) : ℕ`**: `n ^ 2 + 2 ^ (Nat.log 2 (n - 1) + 1) - (Nat.log 2 (n - 1) + 2) * n - 1`.
- **`isPow2Ge4 (n : ℕ) : Prop`**: `4 ≤ n ∧ n = 2 ^ Nat.log 2 n`.
- **`instDecidableIsPow2Ge4 (n : ℕ) : Decidable (isPow2Ge4 n)`**: Compiler-named decidability instance `inferInstanceAs (Decidable (4 ≤ n ∧ n = 2 ^ Nat.log 2 n))`.
- **`eulerianBoundPow2 (n : ℕ) : ℕ`**: `if isPow2Ge4 n then eulerianBound n - 1 else eulerianBound n`.
- **`avoidingBound (n : ℕ) : ℕ`**: `(n - 2) * (n - 1 - Nat.log 2 (n - 3)) + 2 ^ (Nat.log 2 (n - 3) + 1)`.

### 1.5. Automaton-Level Structural Predicates (`AutomatonBounds`, 3 declarations)

- **`IsPseudoEulerian {Q α : Type*} [Fintype Q] [Fintype α] [DecidableEq Q] (A : DFA Q α) : Prop`**: `∃ w : α → ℚ, (∀ a : α, 0 < w a) ∧ (∑ a : α, w a) = 1 ∧ ∀ q : Q, (∑ a : α, ((Finset.univ.filter (fun p : Q => A.δ p a = q)).card : ℚ) * w a) = 1`.
- **`IsStronglyConnected {Q α : Type*} (A : DFA Q α) : Prop`**: `∀ p q : Q, ∃ w : List α, evalWord A p w = q`.
- **`HasAvoidingThresholdAtMost {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (q : Q) (k : ℕ) : Prop`**: `∃ w : List α, w.length ≤ k ∧ IsAvoidWord A q w`.

### 1.6. Compression Threshold Formulas & Prefix Subsets (`CernyWielandtLaws`, 3 declarations)

- **`cmaxCerny (n k : ℕ) : ℕ`**: `(n / k) * (2 * n + 1 - k * (n / k + 1))`.
- **`cmaxWielandt (n k : ℕ) : ℕ`**: `(n / k) * (2 * n - k * (n / k + 1)) + 1`.
- **`prefixSubset (n s : ℕ) : Finset (Fin n)`**: `Finset.univ.filter (fun x : Fin n => x.val < s)`.

### 1.7. Concrete Finite Extremal DFA Witnesses (`ExtremalWitnesses`, 7 declarations)

- **`eul4Witness1 : DFA (Fin 4) Bool`**: Binary 4-state Eulerian DFA with `false : (0,1,2,3) ↦ (0,0,3,2)` and `true : (0,1,2,3) ↦ (1,2,3,1)`.
- **`eul4Witness2 : DFA (Fin 4) Bool`**: Binary 4-state Eulerian DFA with `false : (0,1,2,3) ↦ (0,2,0,3)` and `true : (0,1,2,3) ↦ (1,1,3,2)`.
- **`tern3AvoidWitness : DFA (Fin 3) (Fin 3)`**: Ternary 3-state DFA with letter `0 : (0,1,2) ↦ (1,0,0)`, letter `1 : (0,1,2) ↦ (0,2,1)`, and letter `2 : (0,1,2) ↦ (0,1,0)`.
- **`eul6Witness : DFA (Fin 6) Bool`**: Binary 6-state Eulerian DFA with `false : (0..5) ↦ (0,1,3,4,3,2)` and `true : (0..5) ↦ (1,2,0,5,4,5)`.
- **`martyugin7Witness : DFA (Fin 7) Bool`**: Binary 7-state Eulerian DFA (Martyugin) with `false : (0..6) ↦ (0,2,1,0,4,6,5)` and `true : (0..6) ↦ (1,3,4,5,2,3,6)`.
- **`sink5Witness : DFA (Fin 5) Bool`**: Binary 5-state sink DFA with sink `0`, `false : (0..4) ↦ (0,0,1,4,3)`, and `true : (0..4) ↦ (0,3,3,2,4)`.
- **`sink6Witness : DFA (Fin 6) Bool`**: Binary 6-state sink DFA with sink `0`, `false : (0..5) ↦ (0,0,1,4,5,3)`, and `true : (0..5) ↦ (0,3,3,2,5,4)`.

### 1.8. Kari's 6-State Sporadic Automaton (`KariCorank`, 1 declaration)

- **`kari6DFA : DFA (Fin 6) Bool`**: Kari's 6-state binary automaton `K_6` with `false : (0..5) ↦ (1,2,0,4,5,3)` and `true : (0..5) ↦ (0,1,5,3,2,2)`.

### 1.9. Sink-Free Predicate & Atomic External Literature Inputs (`SinkFreeDFABridge`, 3 declarations)

- **`IsSinkFree {Q α : Type*} (A : DFA Q α) : Prop`**: `∀ z : Q, ¬ IsSinkState A z`.
- **`FranklSubsetCompBound {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop`**: Atomic published theorem of Frankl (1982): every subset `S : Finset Q` with `2 ≤ S.card` admits a compressing word `w` with `w.length ≤ (|Q| - |S| + 1)(|Q| - |S| + 2) / 2`.
- **`PinRank3Bound {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) : Prop`**: Atomic published theorem of Pin (1983) / Klyachko–Rystsov–Spivak (1987): when `4 ≤ Fintype.card Q`, there exists `w : List α` with `w.length ≤ 9` and `(imgSet A w Finset.univ).card ≤ Fintype.card Q - 3` (used solely in `pin_frankl_dfa_bound`).

### 1.10. Exact Subset Threshold Predicates & Remaining Seven Sporadic DFAs (`SmallProfiles`, 9 declarations)

- **`HasExactCompThreshold {Q α : Type*} [DecidableEq Q] (A : DFA Q α) (k d : ℕ) : Prop`**: Every `k`-subset admits a compressing word of length `≤ d`, and some `k`-subset requires length `≥ d` to compress.
- **`HasExactExtThreshold {Q α : Type*} [Fintype Q] [DecidableEq Q] (A : DFA Q α) (s d : ℕ) : Prop`**: Every `s`-subset admits an extending word of length `≤ d`, and some `s`-subset requires length `≥ d` to extend.
- **`b3DFA : DFA (Fin 3) Bool`**: Černý–Pirická–Rosenauerová 3-state binary sporadic `B_3` (`false: (1,0,0)`, `true: (2,0,1)`).
- **`t31DFA : DFA (Fin 3) (Fin 3)`**: Kisielewicz–Szykuła 3-state ternary sporadic `T_{3,1}` (`0: (0,0,2)`, `1: (1,0,2)`, `2: (2,1,0)`).
- **`t32DFA : DFA (Fin 3) (Fin 3)`**: Kisielewicz–Szykuła 3-state ternary sporadic `T_{3,2}` (`0: (0,2,1)`, `1: (1,0,0)`, `2: (1,0,2)`).
- **`cpr4DFA : DFA (Fin 4) Bool`**: Černý–Pirická–Rosenauerová 4-state binary sporadic `CPR_4` (`false: (0,2,3,1)`, `true: (1,0,2,0)`).
- **`t41DFA : DFA (Fin 4) (Fin 3)`**: Kisielewicz–Szykuła 4-state ternary sporadic `T_{4,1}` (`0: (0,1,3,2)`, `1: (0,2,1,1)`, `2: (2,1,0,3)`).
- **`t42DFA : DFA (Fin 4) (Fin 3)`**: Kisielewicz–Szykuła 4-state ternary sporadic `T_{4,2}` (`0: (0,1,3,2)`, `1: (2,3,0,1)`, `2: (3,2,0,2)`).
- **`roman5DFA : DFA (Fin 5) (Fin 3)`**: Roman's 5-state ternary sporadic `R_5` (`0: (1,0,2,3,4)`, `1: (2,2,0,3,4)`, `2: (3,1,4,0,2)`).

---

## 2. Compared Pure-Kernel Lean 4 Theorems (86 of 86 in `Challenge.lean` & `comparator.json`)

Every theorem below is proved in pure-kernel Lean 4 (`CernyAutomata`, zero `sorry`
in the proof library, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}`
only) and listed for exact kernel-`Expr` comparison in `comparator.json`.

### 2.1. Group 1 — Primal–Dual SOS Barrier for `8257/49923` (`C01`–`C14`)

1. **[C01] `shitovConst_eq_display_B`** (Theorem 1(1), supporting): Over `ℚ`, `(7 : ℚ) / 48 + 2 * 15625 / 1597536 = shitovConst` (`8257 / 49923`).
2. **[C02] `shitovConst_eq_unreduced`** (Theorem 1(1), supporting): Over `ℚ`, `(132112 : ℚ) / 798768 = shitovConst`.
3. **[C03] `shitovH_eq`** (Theorem 1(1), supporting): Over `ℚ`, `shitovH = 125 / 16641`.
4. **[C04] `charter_typo_ne_shitovConst`** (Theorem 1(1), supporting): Over `ℚ`, `(132121 : ℚ) / 798768 ≠ shitovConst`.
5. **[C05] `shitov_gcd_unreduced`** (Theorem 1(1), supporting): Over `ℕ`, `Nat.gcd 132112 798768 = 16` and `Nat.gcd 132121 798768 = 1`.
6. **[C06] `cubicEnvelope_sos_identity`** (Theorem 1(1), compound core): For every `x : ℚ`, `cubicEnvelope x shitovG - shitovConst = -(1 / 6) * (x - shitovX0) ^ 2 * (x + 50 / 129)`.
7. **[C07] `cubicEnvelope_le_shitovConst`** (Theorem 1(1), direct main): For every `x : ℚ` with `0 ≤ x`, `cubicEnvelope x shitovG ≤ shitovConst`.
8. **[C08] `cubicEnvelope_eq_shitovConst_iff`** (Theorem 1(1), compound core): For every `x : ℚ` with `0 ≤ x`, `cubicEnvelope x shitovG = shitovConst` if and only if `x = shitovX0`.
9. **[C09] `lemma3_upper_sos_identity`** (Theorem 1(1), compound core): For all `y, z : ℚ`, setting `u := (2 * y - shitovX0) / 4`, `lemma3Upper y z - y ^ 2 / 2 = 2 * (z - u) ^ 2 + 2 * (shitovX0 - u) * y`.
10. **[C10] `lemma3_barrier_all_z`** (Theorem 1(1), direct main): For all `y, z : ℚ` with `shitovX0 ≤ y` and `y ≤ shitovG`, `y ^ 2 / 2 ≤ lemma3Bound y z`, and if `z < shitovX0` then `y ^ 2 / 2 < lemma3Bound y z`.
11. **[C11] `primalS_sum_le_rho`** (Theorem 1(1), compound core): For every `k : ℕ` with `1 ≤ k`, `∑ r ∈ Finset.Ico (50 * k) (125 * k), primalS k r ≤ (50 * k : ℚ)`.
12. **[C12] `primalCubicRatio_closed_form`** (Theorem 1(1), compound core): For every `k : ℕ` with `1 ≤ k`, `primalCubicRatio k = shitovConst + (49575 * (k : ℚ) ^ 2 - 1101 * (k : ℚ) + 6) / (12 * (258 * (k : ℚ)) ^ 3)`.
13. **[C13] `primalCubicRatio_k20`** (Theorem 1(1), compound core): Over `ℚ`, `primalCubicRatio 20 = 45449829331 / 274776192000`, `(8256 : ℚ) / 49923 < primalCubicRatio 20`, and `shitovConst < primalCubicRatio 20`.
14. **[C14] `primalCubicRatio_approaches_shitovConst`** (Theorem 1(1), direct main): For every `k : ℕ` with `1 ≤ k`, `shitovConst < primalCubicRatio k`, and for every `ε : ℚ` with `0 < ε`, there exists `k : ℕ` with `1 ≤ k` and `primalCubicRatio k < shitovConst + ε`.

### 2.2. Group 2 — Explicit 3-Regime Cubic-Plus-Quadratic Bound, Crossovers, & Un-Capped Dual Refutation (`C15`–`C24`)

15. **[C15] `floor_as24ClosedRat`** (Theorem 1(2), supporting): For every `n : ℕ`, `⌊as24ClosedRat n⌋ = (as24ClosedPoly n : ℤ)`.
16. **[C16] `as24_crossover_158_159`** (Theorem 1(2), supporting): Over `ℕ`, `as24ClosedPoly 158 = 657361`, `pinFrankl 158 = 657358`, `as24ClosedPoly 159 = 669889`, and `pinFrankl 159 = 669919`.
17. **[C17] `as24_small_ge_pinFrankl`** (Theorem 1(2), compound core): For every `n : ℕ` with `1 ≤ n` and `n ≤ 158`, `pinFrankl n ≤ as24ClosedPoly n`.
18. **[C18] `as24_lt_pinFrankl_ge_159`** (Theorem 1(2), compound core): For every `n : ℕ` with `159 ≤ n`, `as24ClosedPoly n < pinFrankl n`.
19. **[C19] `three_regime_crossover_1101`** (Theorem 1(2), compound core): `pinFrankl 1100 ≤ threeRegimeClosedPoly 1100`, and for every `n : ℕ` with `1101 ≤ n`, `threeRegimeClosedPoly n < pinFrankl n`.
20. **[C20] `szykula_crossover_724`** (Theorem 1(2), compound core): `pinFrankl 723 ≤ szykulaPoly 723`, and for every `n : ℕ` with `724 ≤ n`, `szykulaPoly n < pinFrankl n`.
21. **[C21] `as24_theorem_1_2_sinkfree_ge_159`** (Theorem 1(2), direct main): For every `n : ℕ` with `159 ≤ n` and every `P : SinkFreeCorankProfile n`, `P.totalReset ≤ as24ClosedPoly n`.
22. **[C22] `rystsov_le_as24ClosedPoly`** (Theorem 1(2), supporting): For every `n : ℕ` with `2 ≤ n`, `n * (n - 1) / 2 ≤ as24ClosedPoly n`.
23. **[C23] `as24_theorem_1_2_all_n`** (Theorem 1(2), direct main): Simultaneously: (1) for every `n : ℕ` with `1 ≤ n ≤ 158`, `pinFrankl n ≤ as24ClosedPoly n`; (2) for every `n : ℕ` with `2 ≤ n`, `n * (n - 1) / 2 ≤ as24ClosedPoly n`; (3) for every `n : ℕ` with `159 ≤ n` and every `P : SinkFreeCorankProfile n`, `P.totalReset ≤ as24ClosedPoly n`; and (4) for every `n : ℕ` with `159 ≤ n`, `as24ClosedPoly n < pinFrankl n`.
24. **[C24] `as24_refute_one_sixth_at_1000`** (Theorem 1(2), direct main): At `n = 1000`, `(125 * 1000) / 258 = 484`, `⌊dualUpperBound 1000 200 200 484⌋ = 165566213`, `oneSixthPoly 1000 = 165561374`, and `(oneSixthPoly 1000 : ℤ) < ⌊dualUpperBound 1000 200 200 484⌋` (refuting `+(1/6) n^2` for the un-capped telescoping dual `dualUpperBound`, not as a DFA lower bound).

### 2.3. Group 3 — `ℚ`-RREF Pivot Bounds, `2^m` Parity Sharpening, `C_5` Collision, & Automaton-Level Bounds (`C25`–`C41`)

25. **[C25] `exists_pivot_coords`** (Theorem 2, compound core): For every `n : ℕ`, every `ℚ`-subspace `V : Submodule ℚ (Fin n → ℚ)`, and every `P : Finset (Fin n)` such that `fun i : P => coordEval V i.1` is linearly independent over `ℚ`, there exists `I : Finset (Fin n)` with `P ⊆ I`, `I.card = Module.finrank ℚ V`, and `Function.Injective (restrictCoords V I)`.
26. **[C26] `card_zeroOne_in_submodule_le`** (Theorem 2, compound core): For every `n : ℕ`, every `V : Submodule ℚ (Fin n → ℚ)`, and every `X : Finset (Fin n → ℚ)` with `∀ v ∈ X, v ∈ V` and `∀ v ∈ X, IsZeroOne v`, `X.card ≤ 2 ^ Module.finrank ℚ V`.
27. **[C27] `card_nonzero_zeroOne_in_submodule_le`** (Theorem 2, compound core): For every `n : ℕ`, every `V : Submodule ℚ (Fin n → ℚ)`, and every `X : Finset (Fin n → ℚ)` with `∀ v ∈ X, v ∈ V`, `∀ v ∈ X, IsZeroOne v`, and `∀ v ∈ X, v ≠ 0`, `X.card ≤ 2 ^ Module.finrank ℚ V - 1`.
28. **[C28] `cor2A_dim_norm0_ge`** (Theorem 2, compound core): For every `n : ℕ` with `1 ≤ n` and every `ℱ : Finset (Finset (Fin n))` such that every `S ∈ ℱ` satisfies `S.Nonempty ∧ S ≠ Finset.univ`, `Nat.log 2 (ℱ.card + 1) ≤ Module.finrank ℚ (Submodule.span ℚ ((insert (onesVec n) (ℱ.image charVec) : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) ⊓ zeroSumSubspace n)`.
29. **[C29] `cor2B_dim_zeroAt_ge`** (Theorem 2, compound core): For every `n : ℕ`, every `q : Fin n`, and every nonempty `ℱ : Finset (Finset (Fin n))` with `∀ S ∈ ℱ, q ∈ S`, `Nat.clog 2 ℱ.card ≤ Module.finrank ℚ (Submodule.span ℚ ((ℱ.image charVec : Finset (Fin n → ℚ)) : Set (Fin n → ℚ)) ⊓ zeroAtSubspace q)`.
30. **[C30] `pow2_distinct_sizes_sum`** (Theorem 2, supporting): For every `m : ℕ` with `2 ≤ m`, `∑ s ∈ Finset.Ico 2 (2 ^ m), s = (2 ^ (m - 1) - 1) * 2 ^ m + (2 ^ (m - 1) - 1)` and `(2 ^ (m - 1) - 1) * 2 ^ m < ∑ s ∈ Finset.Ico 2 (2 ^ m), s`.
31. **[C31] `pow2_complement_sum_parity_sharpening`** (Theorem 2, direct main): For every `m : ℕ` with `2 ≤ m` and every `ℱ : Finset (Finset (Fin (2 ^ m)))` with `ℱ.card = 2 ^ m - 2`, `∀ S ∈ ℱ, 2 ≤ S.card ∧ S.card < 2 ^ m`, and `Set.InjOn Finset.card (ℱ : Set (Finset (Fin (2 ^ m))))`, `m ≤ Module.finrank ℚ (Submodule.span ℚ ((insert (onesVec (2 ^ m)) (ℱ.image charVec) : Finset (Fin (2 ^ m) → ℚ)) : Set (Fin (2 ^ m) → ℚ)) ⊓ zeroSumSubspace (2 ^ m))`.
32. **[C32] `c5_forward_induction_collision`** (Theorem 2, compound core): On `CernyDFA 5`, `imgSet (CernyDFA 5 _) [false] c5CollisionS1 = c5CollisionS2`, and for every `c : Bool` and every `S ∈ ({c5CollisionS1, c5CollisionS2} : Finset (Finset (Fin 5)))`, if `(3 : Fin 5) ∉ imgSet (CernyDFA 5 _) [c] S` or `(imgSet (CernyDFA 5 _) [c] S).card < S.card`, then `imgSet (CernyDFA 5 _) [c] S ∈ ({c5CollisionS1, c5CollisionS2} : Finset (Finset (Fin 5)))`.
33. **[C33] `eulerianBound_eq_sum`** (Theorem 2, supporting): For every `n : ℕ` with `3 ≤ n`, `1 + ∑ j ∈ Finset.Ico 1 (n - 1), (n - Nat.log 2 (j + 1)) = eulerianBound n`.
34. **[C34] `avoidingBound_eq_sum`** (Theorem 2, supporting): For every `n : ℕ` with `4 ≤ n`, `2 + (n - 1) + ∑ j ∈ Finset.Ico 2 (n - 1), (n - Nat.clog 2 j) = avoidingBound n`.
35. **[C35] `eulerianBound_lt_kari`** (Theorem 2, compound core): For every `n : ℕ` with `5 ≤ n`, `eulerianBound n < (n - 1) * (n - 2) + 1`.
36. **[C36] `avoidingBound_lt_szykula`** (Theorem 2, compound core): For every `n : ℕ` with `5 ≤ n`, `avoidingBound n < (n - 1) * (n - 2) + 2`.
37. **[C37] `eulerianBoundPow2_values`** (Theorem 2, supporting): Over `ℕ`, `eulerianBound 4 = 7`, `eulerianBoundPow2 4 = 6`, `eulerianBound 8 = 39`, `eulerianBoundPow2 8 = 38`, `eulerianBound 16 = 191`, `eulerianBoundPow2 16 = 190`, `eulerianBound 32 = 863`, and `eulerianBoundPow2 32 = 862`.
38. **[C38] `isPseudoEulerian_of_isEulerian`** (Theorem 2, supporting): For any finite types `Q, α` with `[Nonempty α]` and `[DecidableEq Q]` and any `A : DFA Q α`, if `IsEulerian A` then `IsPseudoEulerian A`.
39. **[C39] `pseudo_eulerian_reset_threshold_le`** (Theorem 2, direct main): For every `n : ℕ` with `3 ≤ n`, every finite alphabet `α`, and every `A : DFA (Fin n) α` satisfying `IsPseudoEulerian A` and `IsSynchronizing A`, `HasResetThresholdAtMost A (eulerianBoundPow2 n)`.
40. **[C40] `eulerian_reset_threshold_le`** (Theorem 2, direct main): For every `n : ℕ` with `3 ≤ n`, every nonempty finite alphabet `α`, and every `A : DFA (Fin n) α` satisfying `IsEulerian A` and `IsSynchronizing A`, `HasResetThresholdAtMost A (eulerianBoundPow2 n)`.
41. **[C41] `strongly_connected_avoiding_threshold_le`** (Theorem 2, direct main): For every `n : ℕ` with `4 ≤ n`, every alphabet `α`, every `A : DFA (Fin n) α` satisfying `IsStronglyConnected A` and `IsSynchronizing A`, and every state `q : Fin n`, `HasAvoidingThresholdAtMost A q (avoidingBound n)`.

### 2.4. Group 4 — Classical Upper Bounds, Rystsov Sink Theorem, & Exact `C_n`/`W_n` Laws (`C42`–`C55`)

42. **[C42] `cerny_upper_bound`** (Theorem 3, compound core): For every `n : ℕ` with `hn : 2 ≤ n`, `HasResetThresholdAtMost (CernyDFA n hn) ((n - 1) ^ 2)`.
43. **[C43] `wielandt_upper_bound`** (Theorem 3, compound core): For every `n : ℕ` with `hn : 3 ≤ n`, `HasResetThresholdAtMost (WielandtDFA n hn) (n ^ 2 - 3 * n + 3)`.
44. **[C44] `rystsov_sink_reset_threshold_le`** (Theorem 4(1), direct main): For any finite state type `Q` with `[DecidableEq Q]` and `2 ≤ Fintype.card Q`, any alphabet `α`, any `A : DFA Q α` with a sink state `z : Q` (`IsSinkState A z`) and `IsSynchronizing A`, `HasResetThresholdAtMost A (Fintype.card Q * (Fintype.card Q - 1) / 2)`.
45. **[C45] `rystsovSinkDFA_exact_rt`** (Theorem 4(1), direct main): For every `n : ℕ` with `hn : 2 ≤ n`, `HasExactResetThreshold (RystsovSinkDFA n hn) (n * (n - 1) / 2)`.
46. **[C46] `cmaxCerny_two`** (Theorem 3, supporting): For every `n : ℕ` with `2 ≤ n`, `cmaxCerny n 2 = n * (n - 1) / 2`.
47. **[C47] `cmaxCerny_sub_cmaxWielandt`** (Theorem 3, compound core): For all `n, k : ℕ` with `2 ≤ k` and `k ≤ n`, `cmaxCerny n k = cmaxWielandt n k + (n / k - 1)`.
48. **[C48] `cerny_ext_exact`** (Theorem 3, compound core): For every `n : ℕ` with `hn : 2 ≤ n` and every `s : ℕ` with `1 ≤ s` and `s < n`, (1) every `S : Finset (Fin n)` with `S.card = s` admits `w : List Bool` with `w.length ≤ n` and `IsExtWord (CernyDFA n hn) S w`, (2) `prefixSubset n s` admits `w : List Bool` with `w.length = n` and `IsExtWord (CernyDFA n hn) (prefixSubset n s) w`, and (3) every `w : List Bool` satisfying `IsExtWord (CernyDFA n hn) (prefixSubset n s) w` has `n ≤ w.length`.
49. **[C49] `wielandt_ext_exact`** (Theorem 3, compound core): For every `n : ℕ` with `hn : 3 ≤ n` and every `s : ℕ` with `1 ≤ s` and `s < n`, (1) every `S : Finset (Fin n)` with `S.card = s` admits `w : List Bool` with `w.length ≤ n` and `IsExtWord (WielandtDFA n hn) S w`, (2) `prefixSubset n s` admits `w : List Bool` with `w.length = n` and `IsExtWord (WielandtDFA n hn) (prefixSubset n s) w`, and (3) every `w : List Bool` satisfying `IsExtWord (WielandtDFA n hn) (prefixSubset n s) w` has `n ≤ w.length`.
50. **[C50] `wielandt_avoiding_exact`** (Theorem 3, compound core): For every `n : ℕ` with `hn : 3 ≤ n` and every `s : Fin n`, `HasExactAvoidingThreshold (WielandtDFA n hn) s (s.val + 1)`.
51. **[C51] `frobeniusNotInSemigroup`** (Theorem 3, supporting): For every `n : ℕ` with `3 ≤ n` and all `u, v : ℕ`, `u * (n - 1) + v * n ≠ n ^ 2 - 3 * n + 1`.
52. **[C52] `wielandt_exact_rt`** (Theorem 3, direct main): For every `n : ℕ` with `hn : 3 ≤ n`, `HasExactResetThreshold (WielandtDFA n hn) (n ^ 2 - 3 * n + 3)`.
53. **[C53] `cerny_cmax_exact`** (Theorem 3, direct main): For all `n, k : ℕ` with `hn : 2 ≤ n`, `2 ≤ k`, and `k ≤ n`, (1) every `S : Finset (Fin n)` with `S.card = k` admits `w : List Bool` with `w.length ≤ cmaxCerny n k` and `IsCompWord (CernyDFA n hn) S w`, and (2) there exists `S : Finset (Fin n)` with `S.card = k` such that every `w : List Bool` satisfying `IsCompWord (CernyDFA n hn) S w` has `cmaxCerny n k ≤ w.length`.
54. **[C54] `wielandt_cmax_exact`** (Theorem 3, direct main): For all `n, k : ℕ` with `hn : 3 ≤ n`, `2 ≤ k`, and `k ≤ n`, (1) every `S : Finset (Fin n)` with `S.card = k` admits `w : List Bool` with `w.length ≤ cmaxWielandt n k` and `IsCompWord (WielandtDFA n hn) S w`, and (2) there exists `S : Finset (Fin n)` with `S.card = k` such that every `w : List Bool` satisfying `IsCompWord (WielandtDFA n hn) S w` has `cmaxWielandt n k ≤ w.length`.
55. **[C55] `cerny_rank_wall_barrier`** (Theorem 3, direct main): For every `n : ℕ` with `4 ≤ n`, `(n - 1) ^ 2 < ∑ k ∈ Finset.Icc 2 n, cmaxCerny n k`.

### 2.5. Group 5 — Certified Finite Extremal DFA Witnesses (`C56`–`C66`)

56. **[C56] `eul4Witness1_isEulerian`** (Theorem 5, supporting): `IsEulerian eul4Witness1`.
57. **[C57] `eul4Witness1_exact_rt`** (Theorem 5, compound core): `HasExactResetThreshold eul4Witness1 5`.
58. **[C58] `eul4Witness2_isEulerian`** (Theorem 5, supporting): `IsEulerian eul4Witness2`.
59. **[C59] `eul4Witness2_exact_rt`** (Theorem 5, compound core): `HasExactResetThreshold eul4Witness2 5`.
60. **[C60] `tern3AvoidWitness_exact_at_and_rt`** (Theorem 5, compound core): `HasExactAvoidingThreshold tern3AvoidWitness 0 4` and `HasExactResetThreshold tern3AvoidWitness 3`.
61. **[C61] `eul6Witness_isEulerian`** (Theorem 5, supporting): `IsEulerian eul6Witness`.
62. **[C62] `eul6Witness_exact_rt`** (Theorem 5, compound core): `HasExactResetThreshold eul6Witness 14`.
63. **[C63] `martyugin7Witness_isEulerian`** (Theorem 5, supporting): `IsEulerian martyugin7Witness`.
64. **[C64] `martyugin7Witness_exact_rt`** (Theorem 5, compound core): `HasExactResetThreshold martyugin7Witness 22`.
65. **[C65] `sink5Witness_sink_and_exact_rt`** (Theorem 4(2), compound core): `IsSinkState sink5Witness 0` and `HasExactResetThreshold sink5Witness 9`.
66. **[C66] `sink6Witness_sink_and_exact_rt`** (Theorem 4(2), compound core): `IsSinkState sink6Witness 0` and `HasExactResetThreshold sink6Witness 13`.

### 2.6. Group 6 — Kari `K_6` Corank Profile & Universal Binary Sink Maxima for `n = 2, 3, 4, 5` (`C67`–`C74`)

67. **[C67] `kari6_corank4_threshold_eq_17`** (Theorem 3(3), direct main): `HasExactRankThreshold kari6DFA 2 17` (`λ_4(K_6) = 17`, refuting Pin's corank-square bound `4^2 = 16`).
68. **[C68] `kari6_exact_rt`** (Theorem 3(3), compound core): `HasExactResetThreshold kari6DFA 25` (`rt(K_6) = 25`).
69. **[C69] `kari6_corank_profile`** (Theorem 3(3), direct main): Exact full corank threshold sequence `(0, 1, 4, 9, 17, 25)` on `kari6DFA` for ranks `≤ 6, 5, 4, 3, 2, 1`.
70. **[C70] `binary_sink2_max_reset_threshold_eq_1`** (Theorem 4(2), direct main): Every synchronizing 2-state binary DFA with a sink state has reset threshold `≤ 1` (from Rystsov's bound `2 · 1 / 2 = 1`), and there exist `A : DFA (Fin 2) Bool` and `z : Fin 2` with `IsSinkState A z` and `HasExactResetThreshold A 1` (witnessed by `a = (0, 0)`, `b = (0, 1)`).
71. **[C71] `binary_sink3_max_reset_threshold_eq_3`** (Theorem 4(2), direct main): Every synchronizing 3-state binary DFA with a sink state has reset threshold `≤ 3` (from Rystsov's bound `3 · 2 / 2 = 3`), and there exist `A : DFA (Fin 3) Bool` and `z : Fin 3` with `IsSinkState A z` and `HasExactResetThreshold A 3` (witnessed by `a = (0, 0, 2)`, `b = (0, 2, 1)`).
72. **[C72] `binary_sink4_max_reset_threshold_eq_6`** (Theorem 4(2), direct main): Every synchronizing 4-state binary DFA with a sink state has reset threshold `≤ 6` (from Rystsov's bound `4 · 3 / 2 = 6`), and there exist `A : DFA (Fin 4) Bool` and `z : Fin 4` with `IsSinkState A z` and `HasExactResetThreshold A 6` (witnessed by `a = (0, 0, 3, 2)`, `b = (0, 2, 3, 1)`).
73. **[C73] `binary_sink5_reset_threshold_le_9`** (Theorem 4(2), direct main): For every `A : DFA (Fin 5) Bool` and `z : Fin 5` with `IsSinkState A z` and `IsSynchronizing A`, `HasResetThresholdAtMost A 9`.
74. **[C74] `binary_sink5_max_reset_threshold_eq_9`** (Theorem 4(2), direct main): Every synchronizing 5-state binary DFA with a sink state has reset threshold `≤ 9`, and there exist `A : DFA (Fin 5) Bool` and `z : Fin 5` with `IsSinkState A z` and `HasExactResetThreshold A 9`. (The concrete extremizer `sink5Witness` is certified separately in `[C65]`.)

### 2.7. Group 7 — Unconditional Szykuła (2018) Lemma 2 & De-Bundled DFA-to-Profile Bridge (`C75`–`C78`)

75. **[C75] `szykula_lemma2`** (Theorem 1(2), unconditional main): For any finite state type `Q` with `[DecidableEq Q]`, any alphabet `α`, any `A : DFA Q α`, subsets `S, T : Finset Q` with `T.Nonempty` and `T ⊂ S`, and witness word `w : List α` with `¬ (T ⊆ imgSet A w S)`, there exists `w' : List α` with `w'.length ≤ Fintype.card Q - T.card` such that `¬ (T ⊆ imgSet A w' S) ∨ IsCompWord A S w'`.
76. **[C76] `pin_frankl_dfa_bound`** (Theorem 1(2), conditional on atomic Frankl 1982 + Pin 1983): For any finite state type `Q` with `[DecidableEq Q]` and `1 ≤ Fintype.card Q`, any alphabet `α`, and any `A : DFA Q α` satisfying `IsSynchronizing A`, `FranklSubsetCompBound A`, and `PinRank3Bound A`, `HasResetThresholdAtMost A (pinFrankl (Fintype.card Q))` (sole compared theorem using `PinRank3Bound`).
77. **[C77] `as24_sinkfree_dfa_bound_ge_159`** (Theorem 1(2), conditional solely on atomic Frankl 1982): For any finite state type `Q` with `[DecidableEq Q]` and `159 ≤ Fintype.card Q`, any alphabet `α`, and any `A : DFA Q α` satisfying `IsSynchronizing A`, `IsSinkFree A`, and `FranklSubsetCompBound A`, `HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q))`.
78. **[C78] `as24_dfa_bound_all_n`** (Theorem 1(2), conditional solely on atomic Frankl 1982): For any finite state type `Q` with `[DecidableEq Q]` and `1 ≤ Fintype.card Q`, any alphabet `α`, and any `A : DFA Q α` satisfying `IsSynchronizing A` and `FranklSubsetCompBound A`, `HasResetThresholdAtMost A (as24ClosedPoly (Fintype.card Q))` (depends solely on atomic `FranklSubsetCompBound` for all `n ≥ 1`, with no `PinRank3Bound` hypothesis).

### 2.8. Group 8 — Complete Pure-Kernel Profiles for All Eight Sporadic Extremals (`C79`–`C86`)

79. **[C79] `b3_full_profile`** (Theorem 3(3), direct main): On `b3DFA` (`n = 3`, binary), exact reset threshold `4`, exact rank thresholds `(0, 1, 4)` for ranks `≤ 3, 2, 1`, exact compression thresholds `(3, 1)` for subset sizes `k = 2, 3`, exact extension thresholds `(2, 3)` for subset sizes `s = 1, 2`, and exact avoiding thresholds `(3, 2, 1)` for states `0, 1, 2`.
80. **[C80] `t31_full_profile`** (Theorem 3(3), direct main): On `t31DFA` (`n = 3`, ternary), exact reset threshold `4`, exact rank thresholds `(0, 1, 4)` for ranks `≤ 3, 2, 1`, exact compression thresholds `(3, 1)` for subset sizes `k = 2, 3`, exact extension thresholds `(2, 3)` for subset sizes `s = 1, 2`, and exact avoiding thresholds `(2, 1, 3)` for states `0, 1, 2`.
81. **[C81] `t32_full_profile`** (Theorem 3(3), direct main): On `t32DFA` (`n = 3`, ternary), exact reset threshold `4`, exact rank thresholds `(0, 1, 4)` for ranks `≤ 3, 2, 1`, exact compression thresholds `(3, 1)` for subset sizes `k = 2, 3`, exact extension thresholds `(3, 3)` for subset sizes `s = 1, 2`, and exact avoiding thresholds `(3, 2, 1)` for states `0, 1, 2`.
82. **[C82] `cpr4_full_profile`** (Theorem 3(3), direct main): On `cpr4DFA` (`n = 4`, binary), exact reset threshold `9`, exact rank thresholds `(0, 1, 4, 9)` for ranks `≤ 4, 3, 2, 1`, exact compression thresholds `(6, 3, 1)` for subset sizes `k = 2, 3, 4`, exact extension thresholds `(4, 4, 6)` for subset sizes `s = 1, 2, 3`, and exact avoiding thresholds `(6, 2, 3, 1)` for states `0, 1, 2, 3`.
83. **[C83] `t41_full_profile`** (Theorem 3(3), direct main): On `t41DFA` (`n = 4`, ternary), exact reset threshold `9`, exact rank thresholds `(0, 1, 4, 9)` for ranks `≤ 4, 3, 2, 1`, exact compression thresholds `(6, 3, 1)` for subset sizes `k = 2, 3, 4`, exact extension thresholds `(3, 4, 6)` for subset sizes `s = 1, 2, 3`, and exact avoiding thresholds `(3, 6, 2, 1)` for states `0, 1, 2, 3`.
84. **[C84] `t42_full_profile`** (Theorem 3(3), direct main): On `t42DFA` (`n = 4`, ternary), exact reset threshold `9`, exact rank thresholds `(0, 1, 4, 9)` for ranks `≤ 4, 3, 2, 1`, exact compression thresholds `(6, 3, 1)` for subset sizes `k = 2, 3, 4`, exact extension thresholds `(3, 4, 4)` for subset sizes `s = 1, 2, 3`, and exact avoiding thresholds `(4, 1, 3, 2)` for states `0, 1, 2, 3`.
85. **[C85] `roman5_full_profile`** (Theorem 3(3), direct main): On `roman5DFA` (`n = 5`, ternary), exact reset threshold `16`, exact rank thresholds `(0, 1, 4, 9, 16)` for ranks `≤ 5, 4, 3, 2, 1`, exact compression thresholds `(9, 6, 3, 1)` for subset sizes `k = 2, 3, 4, 5`, exact extension thresholds `(3, 4, 7, 7)` for subset sizes `s = 1, 2, 3, 4`, and exact avoiding thresholds `(2, 1, 6, 3, 7)` for states `0, 1, 2, 3, 4`.
86. **[C86] `kari6_comp_ext_avoid_profile`** (Theorem 3(3), direct main): On `kari6DFA` (`n = 6`, binary), exact compression thresholds `(11, 8, 6, 3, 1)` for subset sizes `k = 2, 3, 4, 5, 6`, exact extension thresholds `(4, 4, 7, 8, 8)` for subset sizes `s = 1, 2, 3, 4, 5`, and exact avoiding thresholds `(7, 8, 6, 3, 1, 2)` for states `0, 1, 2, 3, 4, 5` (complementing `kari6_corank_profile` and `kari6_exact_rt` in `[C67]`–`[C69]`).

---

## 3. Revised 16-Claim Headline Ledger & Irreducible Outside-Lean Barriers (`E1`–`E5`)

Černý's general conjecture `rt(A) ≤ (n - 1)^2` remains open and is not claimed. Taking the
DFA-level universal cubic bound (`as24_dfa_bound_all_n`, `[C78]`) as the headline universal
bound, the revised 16-claim headline ledger partitions as **`12` of `16` closed (unconditional)
pure-kernel Lean 4**, **`1` of `16` conditional DFA-level Lean 4** (depending solely on atomic
`FranklSubsetCompBound`), and **`3` of `16` deterministic zero-float Python certificates**:

| # | Headline Claim | Verification Status | Primary Declarations / Certificates |
|---:|---|---|---|
| 1 | Shitov cubic SOS envelope (`8257/49923`, unique optimum `25/129`) | Closed pure-kernel Lean 4 | `C01`–`C08` |
| 2 | Scaled `p`-step Lemma 3 SOS barrier & primal sequence | Closed pure-kernel Lean 4 | `C09`–`C14` |
| 3 | Closed-form crossovers (`159`, `724`, `1101`) & `n = 1000` un-capped dual refutation | Closed pure-kernel Lean 4 | `C15`–`C20`, `C24` |
| 4 | Universal DFA-level cubic bound `rt(A) ≤ ⌊(8257/49923) n^3 + (1/5) n^2⌋` (`n ≥ 1`) | Conditional Lean 4 (solely atomic Frankl 1982) | `C78` (`C75` unconditional; `C21`–`C23` closed on `SinkFreeCorankProfile`; `C76` uses Frankl + Pin) |
| 5 | Discrete finite-`n` coupled LP (`n ≤ 40`), telescoping, & Lemma 10 scans | Python certificate (`E2`) | `paper/recompute.py` |
| 6 | `ℚ`-RREF pivot bounds & `2^m` complement-sum parity sharpening | Closed pure-kernel Lean 4 | `C25`–`C37` |
| 7 | DFA-level Eulerian, pseudo-Eulerian, & strongly connected avoiding bounds | Closed pure-kernel Lean 4 | `C38`–`C41` |
| 8 | Exact `C_n` extension threshold `e_max = n` & reset upper bound `(n - 1)^2` | Closed pure-kernel Lean 4 | `C42`, `C48` |
| 9 | Exact all-`(n, k)` `C_n` compression law & rank-wall barrier | Closed pure-kernel Lean 4 | `C46`, `C53`, `C55` |
| 10 | Exact `W_n` Frobenius reset law `n^2 - 3n + 3` | Closed pure-kernel Lean 4 | `C43`, `C51`, `C52` |
| 11 | Exact all-`(n, k)` `W_n` compression, extension, & avoiding laws | Closed pure-kernel Lean 4 | `C47`, `C49`, `C50`, `C54` |
| 12 | Rystsov sink upper bound `n(n - 1)/2` & `(n - 1)`-letter sharpness witness | Closed pure-kernel Lean 4 | `C44`, `C45` |
| 13 | Universal binary sink synchronizing maxima `1, 3, 6, 9` for `n = 2, 3, 4, 5` | Closed pure-kernel Lean 4 | `C70`–`C74` |
| 14 | All `7` finite extremal DFA witnesses (`n ∈ {3, 4, 5, 6, 7}`) | Closed pure-kernel Lean 4 | `C56`–`C66` |
| 15 | Arbitrary-alphabet `n = 3` full orbit spectrum (`m1_verify.py`/`m1_receipt.json`) & `n = 4` exhaustive upper tail `rt ≥ 8` (with all 8 sporadic profiles `n = 3..6` closed in Lean) | Python certificate (`E4`; 8 sporadic profiles closed in Lean via `C67`–`C69`, `C79`–`C86`) | `m1_verify.py`/`m1_receipt.json` + `paper/recompute.py` + `KariCorank.lean`/`SmallProfiles.lean` |
| 16 | Exhaustive small-`n` canonical binary orbit censuses (avoiding `n ≤ 5`, Eulerian `n ≤ 6`, general binary `n ≤ 5`) | Python certificate (`E3`; sink maxima `n = 2..5` and `sink6Witness` closed in Lean; sink orbit multiplicities outside both Lean and `paper/recompute.py`, `E5`) | `paper/recompute.py` + `Sink5Bound.lean` |

*Legacy archived-manuscript reconciliation:* The older archived 14-page preprint in `paper/` predates the `AutomatonBounds.lean`, `KariCorank.lean`, `Sink5Bound.lean`, `SinkFreeDFABridge.lean`, and `SmallProfiles.lean` upgrades and originally separated the binary sink census and subclass catalog into a fourth certificate row (on that legacy 16-row table, `11` of `16` rows are completely closed in Lean, `1` is conditional, and `4` retain external certificate components; the revised 16-claim ledger above separates the now-Lean-closed universal binary sink maxima [Item 13] and consolidates the remaining small-`n` orbit multiplicity censuses into Item 16). In addition, while `wielandt_exact_rt` (`C52`) and `wielandt_cmax_exact` (`C54`) prove the all-`n` reset and all-`(n, k)` compression laws for `W_n` in Lean 4, the single `n = 8` intermediate corank vector `(0, 1, 3, 5, 7, 11, 19, 43)` referenced in the original catalog title is a finite subset-BFS computation from the archived paper and is not among the 86 Lean theorems.

The remaining narrowed outside-Lean barriers (`E1`–`E5`) stay outside pure-kernel Lean 4 for genuine Mathlib-coverage or large-orbit compute-scale reasons documented in `../BARRIERS.md`:

- **[E1] Narrowed Atomic External Literature Inputs (`external_literature_not_in_mathlib`):** Szykuła's (2018) Lemma 2 (`C75`) and the entire DFA-to-corank-profile construction (`C76`–`C78`, including singleton-fiber antecedents, odd endpoint, parity-bin grouping, `T = S`, composition, telescoping, the unshaved small-`n` Frankl bound, and Pin's `-1` saving) are proved in pure-kernel Lean 4. Only two atomic external published theorems remain outside Mathlib `v4.35.0`: `FranklSubsetCompBound` (Frankl 1982 skew set-pair theorem via exterior algebra `⋀^2`), which is the **sole** external input for `as24_sinkfree_dfa_bound_ge_159` (`C77`, for `n ≥ 159`) and `as24_dfa_bound_all_n` (`C78`, for all `n ≥ 1`), and `PinRank3Bound` (Pin 1983 / Klyachko–Rystsov–Spivak 1987 `λ_3 ≤ 9` for `n ≥ 4`), used **solely** in `pin_frankl_dfa_bound` (`C76`) (`../BARRIERS.md` §1).
- **[E2] Discrete Finite-`n` Coupled Shitov LP & Telescoping Crossover Scans (`external_compute_scale`):** Exact `Fraction` coupled Shitov LP solves (`n ≤ 40`, crossing Pin–Frankl at `15/25`) and discrete Abel-summation / telescoping crossover scans across `n ≤ 1101` (`42/58`, `100/128`, Szykuła Lemma 10 `361/415`) exceed pure-kernel Lean reduction scale without `native_decide` and remain deterministic zero-float Python certificates while all closed-form polynomial crossovers (`159`, `724`, `1101`) and the `n = 1000` un-capped dual refutation are proved in Lean 4 (`../BARRIERS.md` §2.1).
- **[E3] Exhaustive Small-`n` Avoiding & Binary Eulerian Synchronizing Orbit Censuses (`external_compute_scale`):** Canonical `S_n × S_2` isomorphism classification and subset-BFS across `10,180` strongly connected synchronizing binary DFAs at `n = 5` (OEIS `A245686`; `10,599` cumulative for `n ≤ 5`, vs. `10,701` strongly connected classes at `n = 5` without requiring synchronization), `4,129` binary Eulerian synchronizing DFAs at `n = 6` (`4,549` cumulative for `n ≤ 6`, replayed in `paper/recompute.py`; the `n = 7` count `59,273` is reported in the manuscript outside `paper/recompute.py`, while `martyugin7Witness` is certified in Lean 4), and `34,265` general binary synchronizing classes at `n = 5` (OEIS `A230401`; `35,436` cumulative for `n ≤ 5`) exceed pure-kernel Lean reduction scale and remain deterministic integer Python certificates while the extremal witnesses `eul4Witness1`, `eul4Witness2`, `tern3AvoidWitness`, `eul6Witness`, and `martyugin7Witness` are certified in Lean 4 (`../BARRIERS.md` §2.2).
- **[E4] Arbitrary-Alphabet `n = 3` Full Orbit Spectrum & `n = 4` Exhaustive Upper Tail `rt ≥ 8` (narrowed, `external_compute_scale`):** While the 3-state nonempty reduced action-set orbit total `11,193,343 = ((2^26 - 1) + 3(2^14 - 1) + 2(2^10 - 1)) / 6` is an elementary Burnside count, exhaustively classifying the synchronization status and full reset-threshold distribution across all `11,193,343` orbits at `n = 3` (`44` nonsynchronizing; synchronizing histogram `1: 9,793,024`, `2: 1,399,900`, `3: 360`, `4: 15`, `4` irreducible `rt = 4` cores) and the exhaustive upper tail `rt ≥ 8` at `n = 4` (`12` reduced classes at `rt = 9` with `4` irreducible cores, `447` at `rt = 8` with `26` irreducible cores; no histogram below `rt = 8`) remain deterministic Python certificates in `evidence/pod/theoretician/m1_verify.py` and `m1_receipt.json` (with the `n = 3` orbit total and `n = 4` tail counts `12`/`447` checked in `paper/recompute.py`, reproducing Don–Zantema–de Bondt's published small-state spectra). All eight sporadic extremal DFA profiles (`B_3`, `T_{3,1}`, `T_{3,2}`, `CPR_4`, `T_{4,1}`, `T_{4,2}`, `R_5`, `K_6`: exact `rt`, rank, `c_max`, `e_max`, and avoiding thresholds) are proved in pure-kernel Lean 4 (`../BARRIERS.md` §2.3).
- **[E5] Unformalized Binary Sink Orbit-Class Multiplicity Distributions & Published Subclass Bound Evaluations (narrowed, `external_compute_scale`):** Full orbit-class multiplicity distributions for synchronizing binary sink automata (`n ≤ 5` and `n = 6`) remain outside both pure-kernel Lean 4 and `paper/recompute.py` (at lines 402–404, `paper/recompute.py` verifies only the four maxima `1, 3, 6, 9` for `n = 2..5` and the single `n = 6` witness `sink6Witness` with `rt = 13`, all five of which are proved unconditionally in pure-kernel Lean 4 via `C66` and `C70`–`C74`), while the circular, orientable, and order-monotonic comparison curves in `paper/figures/make_figures.py` (`n = 2..10`) are finite evaluations of published literature upper-bound formulas (`(n - 1)^2` and `n - 1`), not empirical Python census certificates; Rystsov's general `n(n - 1)/2` theorem, `RystsovSinkDFA`, `sink5Witness`, `sink6Witness`, and all four universal binary sink maxima `1, 3, 6, 9` for `n = 2, 3, 4, 5` (`binary_sink2_max_reset_threshold_eq_1`, `binary_sink3_max_reset_threshold_eq_3`, `binary_sink4_max_reset_threshold_eq_6`, `binary_sink5_reset_threshold_le_9`, `binary_sink5_max_reset_threshold_eq_9`) are proved in pure-kernel Lean 4 (`../BARRIERS.md` §2.4).
