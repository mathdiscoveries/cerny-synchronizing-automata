/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-!
# Zero-Mathlib Pure-Kernel Certificate Core for Eight Named Sporadic Extremal Examples

Pure Lean 4 (`Init`-only, zero Mathlib, zero `native_decide`) structural evaluators and
`decide +kernel` certificates for eight named non-Černý sporadic extremal transition
tables (`B_3`, `T_{3,1}`, `T_{3,2}`, `CPR_4`, `T_{4,1}`, `T_{4,2}`, `R_5`, and `K_6`
compression/extension/avoiding profiles; completeness for `n = 3..6` is not established here):

- Pure `Nat` arithmetic bit extraction (`bitAt m q = (m / 2^q) % 2 == 1`) and `maskOfPred`
  avoiding bitwise well-founded recursion inside the kernel.
- Forward 1-Lipschitz distance tables (`checkFwdDist`, `checkRankExact`, `checkSyncExact`,
  `checkAvoidExact`).
- Backward pair-merging 1-Lipschitz distance tables and pair witness words (`checkPairDist`,
  `checkPairWords`, `checkCompExact`).
- Preimage extension witness tables and 1-Lipschitz preimage distance tables (`checkExtExact`).
-/

@[expose] public section

namespace CernyAutomata.SmallProfilesCore

def bitAt (m q : Nat) : Bool :=
  (m / 2 ^ q) % 2 == 1

def popcount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => popcount n m + if bitAt m n then 1 else 0

def nthNat : List Nat → Nat → Nat → Nat
  | [], _, d => d
  | x :: _, 0, _ => x
  | _ :: xs, i + 1, d => nthNat xs i d

def nthListNat : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthListNat xs i

def allBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | k + 1, p => allBelow k p && p k

def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => anyBelow k p || p k

def maskOfPred (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => maskOfPred p k + if p k then 2 ^ k else 0

def stepState (tbl : List (List Nat)) (a q : Nat) : Nat :=
  nthNat (nthListNat tbl a) q 0

def evalState (tbl : List (List Nat)) : List Nat → Nat → Nat
  | [], q => q
  | a :: w, q => evalState tbl w (stepState tbl a q)

def hasFwdBit (n : Nat) (tbl : List (List Nat)) (a m y : Nat) : Bool :=
  anyBelow n fun q => bitAt m q && (stepState tbl a q == y)

def fwdStep (n : Nat) (tbl : List (List Nat)) (a m : Nat) : Nat :=
  maskOfPred (fun y => hasFwdBit n tbl a m y) n

def evalFwd (n : Nat) (tbl : List (List Nat)) : List Nat → Nat → Nat
  | [], m => m
  | a :: w, m => evalFwd n tbl w (fwdStep n tbl a m)

def preStep (n : Nat) (tbl : List (List Nat)) (a m : Nat) : Nat :=
  maskOfPred (fun q => bitAt m (stepState tbl a q)) n

def evalPreRev (n : Nat) (tbl : List (List Nat)) : List Nat → Nat → Nat
  | [], m => m
  | a :: w, m => evalPreRev n tbl w (preStep n tbl a m)

def validWord (numLetters : Nat) : List Nat → Bool
  | [] => true
  | a :: w => decide (a < numLetters) && validWord numLetters w

def checkFwdDist (n numLetters : Nat) (tbl : List (List Nat)) (dist : List Nat) : Bool :=
  (nthNat dist (2 ^ n - 1) 99 == 0) &&
  allBelow (2 ^ n) fun m =>
    allBelow numLetters fun a =>
      decide (nthNat dist (fwdStep n tbl a m) 99 ≤ nthNat dist m 99 + 1)

def checkRankExact (n numLetters : Nat) (tbl : List (List Nat)) (dist : List Nat)
    (r k : Nat) (w : List Nat) : Bool :=
  validWord numLetters w &&
  ((w.length == k) &&
   (decide (popcount n (evalFwd n tbl w (2 ^ n - 1)) ≤ r) &&
    allBelow (2 ^ n) fun m =>
      decide (r < popcount n m) || decide (k ≤ nthNat dist m 99)))

def checkSyncExact (n numLetters : Nat) (tbl : List (List Nat)) (dist : List Nat)
    (k t : Nat) (w : List Nat) : Bool :=
  validWord numLetters w &&
  ((w.length == k) &&
   (decide (t < n) &&
    ((evalFwd n tbl w (2 ^ n - 1) == 2 ^ t) &&
     allBelow n fun q => decide (k ≤ nthNat dist (2 ^ q) 99))))

def checkAvoidExact (n numLetters : Nat) (tbl : List (List Nat)) (dist : List Nat)
    (q k : Nat) (w : List Nat) : Bool :=
  validWord numLetters w &&
  ((w.length == k) &&
   (!(bitAt (evalFwd n tbl w (2 ^ n - 1)) q) &&
    allBelow (2 ^ n) fun m =>
      bitAt m q || decide (k ≤ nthNat dist m 99)))

def checkPairDist (n numLetters : Nat) (tbl : List (List Nat)) (pairDist : List Nat) : Bool :=
  allBelow n (fun x => nthNat pairDist (x * n + x) 99 == 0) &&
  allBelow n fun x =>
    allBelow n fun y =>
      allBelow numLetters fun a =>
        decide (nthNat pairDist (x * n + y) 99 ≤
          nthNat pairDist (stepState tbl a x * n + stepState tbl a y) 99 + 1)

def checkPairWords (n numLetters : Nat) (tbl : List (List Nat))
    (pairWords : List (List Nat)) : Bool :=
  allBelow n fun x =>
    allBelow n fun y =>
      if x < y then
        let w := nthListNat pairWords (x * n + y)
        validWord numLetters w && (evalState tbl w x == evalState tbl w y)
      else true

def checkCompExact (n : Nat) (pairDist : List Nat) (pairWords : List (List Nat))
    (k d mStar : Nat) : Bool :=
  allBelow (2 ^ n) (fun m =>
    if popcount n m == k then
      anyBelow n fun x =>
        anyBelow n fun y =>
          decide (x < y) &&
          (bitAt m x &&
           (bitAt m y &&
            decide ((nthListNat pairWords (x * n + y)).length ≤ d)))
    else true) &&
  ((popcount n mStar == k) &&
   allBelow n (fun x =>
     allBelow n fun y =>
       if bitAt mStar x && (bitAt mStar y && decide (x ≠ y)) then
         decide (d ≤ nthNat pairDist (x * n + y) 99)
       else true))

def checkExtExact (n numLetters : Nat) (tbl : List (List Nat))
    (extWords : List (List Nat)) (s d mStar : Nat) (preDist : List Nat) : Bool :=
  allBelow (2 ^ n) (fun m =>
    if popcount n m == s then
      let w := nthListNat extWords m
      validWord numLetters w &&
      (decide (w.length ≤ d) &&
       decide (s < popcount n (evalPreRev n tbl w m)))
    else true) &&
  (decide (mStar < 2 ^ n) &&
   ((popcount n mStar == s) &&
    ((nthNat preDist mStar 99 == 0) &&
     (allBelow (2 ^ n) (fun m =>
        allBelow numLetters fun a =>
          decide (nthNat preDist (preStep n tbl a m) 99 ≤ nthNat preDist m 99 + 1)) &&
      allBelow (2 ^ n) (fun m =>
        decide (popcount n m ≤ s) || decide (d ≤ nthNat preDist m 99))))))

/-! ### Certificates for `B_3` (`n = 3`, `|Σ| = 2`) -/

def b3Tbl : List (List Nat) :=
  [
    [1, 0, 0],
    [2, 0, 1]
  ]

def b3FwdDist : List Nat :=
  [99, 4, 5, 1, 5, 2, 3, 0]

def b3PairDist : List Nat :=
  [0, 3, 2, 3, 0, 1, 2, 1, 0]

def b3PairWords : List (List Nat) :=
  [
    [],
    [1, 1, 0],
    [1, 0],
    [1, 1, 0],
    [],
    [0],
    [1, 0],
    [0],
    []
  ]

def b3ExtWords : List (List Nat) :=
  [
    [],
    [0],
    [0, 0],
    [0],
    [1, 0],
    [1, 0],
    [1, 1, 0],
    []
  ]

def b3PreDist1 : List Nat :=
  [1, 1, 2, 4, 0, 3, 2, 5]

def b3PreDist2 : List Nat :=
  [4, 1, 2, 2, 3, 1, 0, 3]

theorem b3_fwd_ok : checkFwdDist 3 2 b3Tbl b3FwdDist = true := by
  decide +kernel

theorem b3_pairDist_ok : checkPairDist 3 2 b3Tbl b3PairDist = true := by
  decide +kernel

theorem b3_pairWords_ok : checkPairWords 3 2 b3Tbl b3PairWords = true := by
  decide +kernel

def b3SyncWord : List Nat := [0, 1, 1, 0]
theorem b3_sync_ok : checkSyncExact 3 2 b3Tbl b3FwdDist 4 0 b3SyncWord = true := by
  decide +kernel

def b3RankWord3 : List Nat := []
theorem b3_rank_3_ok : checkRankExact 3 2 b3Tbl b3FwdDist 3 0 b3RankWord3 = true := by
  decide +kernel

def b3RankWord2 : List Nat := [0]
theorem b3_rank_2_ok : checkRankExact 3 2 b3Tbl b3FwdDist 2 1 b3RankWord2 = true := by
  decide +kernel

def b3RankWord1 : List Nat := [0, 1, 1, 0]
theorem b3_rank_1_ok : checkRankExact 3 2 b3Tbl b3FwdDist 1 4 b3RankWord1 = true := by
  decide +kernel

def b3AvoidWord0 : List Nat := [0, 1, 1]
theorem b3_avoid_0_ok : checkAvoidExact 3 2 b3Tbl b3FwdDist 0 3 b3AvoidWord0 = true := by
  decide +kernel

def b3AvoidWord1 : List Nat := [0, 1]
theorem b3_avoid_1_ok : checkAvoidExact 3 2 b3Tbl b3FwdDist 1 2 b3AvoidWord1 = true := by
  decide +kernel

def b3AvoidWord2 : List Nat := [0]
theorem b3_avoid_2_ok : checkAvoidExact 3 2 b3Tbl b3FwdDist 2 1 b3AvoidWord2 = true := by
  decide +kernel

theorem b3_comp_2_ok : checkCompExact 3 b3PairDist b3PairWords 2 3 3 = true := by
  decide +kernel

theorem b3_comp_3_ok : checkCompExact 3 b3PairDist b3PairWords 3 1 7 = true := by
  decide +kernel

theorem b3_ext_1_ok : checkExtExact 3 2 b3Tbl b3ExtWords 1 2 4 b3PreDist1 = true := by
  decide +kernel

theorem b3_ext_2_ok : checkExtExact 3 2 b3Tbl b3ExtWords 2 3 6 b3PreDist2 = true := by
  decide +kernel

/-! ### Certificates for `T3_1` (`n = 3`, `|Σ| = 3`) -/

def t31Tbl : List (List Nat) :=
  [
    [0, 0, 2],
    [1, 0, 2],
    [2, 1, 0]
  ]

def t31FwdDist : List Nat :=
  [99, 4, 5, 3, 5, 1, 2, 0]

def t31PairDist : List Nat :=
  [0, 1, 3, 1, 0, 2, 3, 2, 0]

def t31PairWords : List (List Nat) :=
  [
    [],
    [0],
    [1, 2, 0],
    [0],
    [],
    [2, 0],
    [1, 2, 0],
    [2, 0],
    []
  ]

def t31ExtWords : List (List Nat) :=
  [
    [],
    [0],
    [1, 0],
    [2, 1, 0],
    [2, 0],
    [0],
    [1, 0],
    []
  ]

def t31PreDist1 : List Nat :=
  [3, 1, 2, 2, 0, 4, 3, 5]

def t31PreDist2 : List Nat :=
  [5, 3, 4, 0, 2, 2, 1, 3]

theorem t31_fwd_ok : checkFwdDist 3 3 t31Tbl t31FwdDist = true := by
  decide +kernel

theorem t31_pairDist_ok : checkPairDist 3 3 t31Tbl t31PairDist = true := by
  decide +kernel

theorem t31_pairWords_ok : checkPairWords 3 3 t31Tbl t31PairWords = true := by
  decide +kernel

def t31SyncWord : List Nat := [0, 1, 2, 0]
theorem t31_sync_ok : checkSyncExact 3 3 t31Tbl t31FwdDist 4 0 t31SyncWord = true := by
  decide +kernel

def t31RankWord3 : List Nat := []
theorem t31_rank_3_ok : checkRankExact 3 3 t31Tbl t31FwdDist 3 0 t31RankWord3 = true := by
  decide +kernel

def t31RankWord2 : List Nat := [0]
theorem t31_rank_2_ok : checkRankExact 3 3 t31Tbl t31FwdDist 2 1 t31RankWord2 = true := by
  decide +kernel

def t31RankWord1 : List Nat := [0, 1, 2, 0]
theorem t31_rank_1_ok : checkRankExact 3 3 t31Tbl t31FwdDist 1 4 t31RankWord1 = true := by
  decide +kernel

def t31AvoidWord0 : List Nat := [0, 1]
theorem t31_avoid_0_ok : checkAvoidExact 3 3 t31Tbl t31FwdDist 0 2 t31AvoidWord0 = true := by
  decide +kernel

def t31AvoidWord1 : List Nat := [0]
theorem t31_avoid_1_ok : checkAvoidExact 3 3 t31Tbl t31FwdDist 1 1 t31AvoidWord1 = true := by
  decide +kernel

def t31AvoidWord2 : List Nat := [0, 1, 2]
theorem t31_avoid_2_ok : checkAvoidExact 3 3 t31Tbl t31FwdDist 2 3 t31AvoidWord2 = true := by
  decide +kernel

theorem t31_comp_2_ok : checkCompExact 3 t31PairDist t31PairWords 2 3 5 = true := by
  decide +kernel

theorem t31_comp_3_ok : checkCompExact 3 t31PairDist t31PairWords 3 1 7 = true := by
  decide +kernel

theorem t31_ext_1_ok : checkExtExact 3 3 t31Tbl t31ExtWords 1 2 4 t31PreDist1 = true := by
  decide +kernel

theorem t31_ext_2_ok : checkExtExact 3 3 t31Tbl t31ExtWords 2 3 3 t31PreDist2 = true := by
  decide +kernel

/-! ### Certificates for `T3_2` (`n = 3`, `|Σ| = 3`) -/

def t32Tbl : List (List Nat) :=
  [
    [0, 2, 1],
    [1, 0, 0],
    [1, 0, 2]
  ]

def t32FwdDist : List Nat :=
  [99, 4, 5, 1, 6, 2, 3, 0]

def t32PairDist : List Nat :=
  [0, 3, 2, 3, 0, 1, 2, 1, 0]

def t32PairWords : List (List Nat) :=
  [
    [],
    [0, 2, 1],
    [2, 1],
    [0, 2, 1],
    [],
    [1],
    [2, 1],
    [1],
    []
  ]

def t32ExtWords : List (List Nat) :=
  [
    [],
    [1],
    [1, 1],
    [1],
    [0, 1, 1],
    [0, 1],
    [2, 0, 1],
    []
  ]

def t32PreDist1 : List Nat :=
  [1, 2, 1, 5, 0, 4, 3, 6]

def t32PreDist2 : List Nat :=
  [4, 1, 2, 2, 3, 1, 0, 3]

theorem t32_fwd_ok : checkFwdDist 3 3 t32Tbl t32FwdDist = true := by
  decide +kernel

theorem t32_pairDist_ok : checkPairDist 3 3 t32Tbl t32PairDist = true := by
  decide +kernel

theorem t32_pairWords_ok : checkPairWords 3 3 t32Tbl t32PairWords = true := by
  decide +kernel

def t32SyncWord : List Nat := [1, 0, 2, 1]
theorem t32_sync_ok : checkSyncExact 3 3 t32Tbl t32FwdDist 4 0 t32SyncWord = true := by
  decide +kernel

def t32RankWord3 : List Nat := []
theorem t32_rank_3_ok : checkRankExact 3 3 t32Tbl t32FwdDist 3 0 t32RankWord3 = true := by
  decide +kernel

def t32RankWord2 : List Nat := [1]
theorem t32_rank_2_ok : checkRankExact 3 3 t32Tbl t32FwdDist 2 1 t32RankWord2 = true := by
  decide +kernel

def t32RankWord1 : List Nat := [1, 0, 2, 1]
theorem t32_rank_1_ok : checkRankExact 3 3 t32Tbl t32FwdDist 1 4 t32RankWord1 = true := by
  decide +kernel

def t32AvoidWord0 : List Nat := [1, 0, 2]
theorem t32_avoid_0_ok : checkAvoidExact 3 3 t32Tbl t32FwdDist 0 3 t32AvoidWord0 = true := by
  decide +kernel

def t32AvoidWord1 : List Nat := [1, 0]
theorem t32_avoid_1_ok : checkAvoidExact 3 3 t32Tbl t32FwdDist 1 2 t32AvoidWord1 = true := by
  decide +kernel

def t32AvoidWord2 : List Nat := [1]
theorem t32_avoid_2_ok : checkAvoidExact 3 3 t32Tbl t32FwdDist 2 1 t32AvoidWord2 = true := by
  decide +kernel

theorem t32_comp_2_ok : checkCompExact 3 t32PairDist t32PairWords 2 3 3 = true := by
  decide +kernel

theorem t32_comp_3_ok : checkCompExact 3 t32PairDist t32PairWords 3 1 7 = true := by
  decide +kernel

theorem t32_ext_1_ok : checkExtExact 3 3 t32Tbl t32ExtWords 1 3 4 t32PreDist1 = true := by
  decide +kernel

theorem t32_ext_2_ok : checkExtExact 3 3 t32Tbl t32ExtWords 2 3 6 t32PreDist2 = true := by
  decide +kernel

/-! ### Certificates for `CPR_4` (`n = 4`, `|Σ| = 2`) -/

def cpr4Tbl : List (List Nat) :=
  [
    [0, 2, 3, 1],
    [1, 0, 2, 0]
  ]

def cpr4FwdDist : List Nat :=
  [99, 9, 10, 4, 11, 5, 6, 1, 12, 6, 8, 3, 7, 2, 99, 0]

def cpr4PairDist : List Nat :=
  [0, 5, 4, 6, 5, 0, 3, 1, 4, 3, 0, 2, 6, 1, 2, 0]

def cpr4PairWords : List (List Nat) :=
  [
    [],
    [0, 1, 0, 0, 1],
    [1, 0, 0, 1],
    [1, 0, 1, 0, 0, 1],
    [0, 1, 0, 0, 1],
    [],
    [0, 0, 1],
    [1],
    [1, 0, 0, 1],
    [0, 0, 1],
    [],
    [0, 1],
    [0, 0, 1, 0, 0, 1],
    [1],
    [0, 1],
    []
  ]

def cpr4ExtWords : List (List Nat) :=
  [
    [],
    [1],
    [1, 1],
    [1],
    [0, 1, 1],
    [1],
    [1, 1],
    [1],
    [0, 0, 1, 1],
    [0, 1],
    [0, 0, 1, 1],
    [0, 0, 1],
    [0, 1, 1],
    [0, 1],
    [1, 0, 1, 0, 0, 1],
    []
  ]

def cpr4PreDist1 : List Nat :=
  [1, 3, 2, 8, 1, 7, 6, 11, 0, 9, 4, 9, 5, 10, 8, 12]

def cpr4PreDist2 : List Nat :=
  [5, 1, 3, 4, 2, 3, 2, 7, 4, 5, 0, 5, 1, 6, 4, 8]

def cpr4PreDist3 : List Nat :=
  [9, 5, 7, 2, 6, 1, 6, 5, 8, 3, 4, 3, 5, 4, 0, 6]

theorem cpr4_fwd_ok : checkFwdDist 4 2 cpr4Tbl cpr4FwdDist = true := by
  decide +kernel

theorem cpr4_pairDist_ok : checkPairDist 4 2 cpr4Tbl cpr4PairDist = true := by
  decide +kernel

theorem cpr4_pairWords_ok : checkPairWords 4 2 cpr4Tbl cpr4PairWords = true := by
  decide +kernel

def cpr4SyncWord : List Nat := [1, 0, 0, 1, 0, 1, 0, 0, 1]
theorem cpr4_sync_ok : checkSyncExact 4 2 cpr4Tbl cpr4FwdDist 9 0 cpr4SyncWord = true := by
  decide +kernel

def cpr4RankWord4 : List Nat := []
theorem cpr4_rank_4_ok : checkRankExact 4 2 cpr4Tbl cpr4FwdDist 4 0 cpr4RankWord4 = true := by
  decide +kernel

def cpr4RankWord3 : List Nat := [1]
theorem cpr4_rank_3_ok : checkRankExact 4 2 cpr4Tbl cpr4FwdDist 3 1 cpr4RankWord3 = true := by
  decide +kernel

def cpr4RankWord2 : List Nat := [1, 0, 0, 1]
theorem cpr4_rank_2_ok : checkRankExact 4 2 cpr4Tbl cpr4FwdDist 2 4 cpr4RankWord2 = true := by
  decide +kernel

def cpr4RankWord1 : List Nat := [1, 0, 0, 1, 0, 1, 0, 0, 1]
theorem cpr4_rank_1_ok : checkRankExact 4 2 cpr4Tbl cpr4FwdDist 1 9 cpr4RankWord1 = true := by
  decide +kernel

def cpr4AvoidWord0 : List Nat := [1, 0, 0, 1, 0, 1]
theorem cpr4_avoid_0_ok : checkAvoidExact 4 2 cpr4Tbl cpr4FwdDist 0 6 cpr4AvoidWord0 = true := by
  decide +kernel

def cpr4AvoidWord1 : List Nat := [1, 0]
theorem cpr4_avoid_1_ok : checkAvoidExact 4 2 cpr4Tbl cpr4FwdDist 1 2 cpr4AvoidWord1 = true := by
  decide +kernel

def cpr4AvoidWord2 : List Nat := [1, 0, 0]
theorem cpr4_avoid_2_ok : checkAvoidExact 4 2 cpr4Tbl cpr4FwdDist 2 3 cpr4AvoidWord2 = true := by
  decide +kernel

def cpr4AvoidWord3 : List Nat := [1]
theorem cpr4_avoid_3_ok : checkAvoidExact 4 2 cpr4Tbl cpr4FwdDist 3 1 cpr4AvoidWord3 = true := by
  decide +kernel

theorem cpr4_comp_2_ok : checkCompExact 4 cpr4PairDist cpr4PairWords 2 6 9 = true := by
  decide +kernel

theorem cpr4_comp_3_ok : checkCompExact 4 cpr4PairDist cpr4PairWords 3 3 7 = true := by
  decide +kernel

theorem cpr4_comp_4_ok : checkCompExact 4 cpr4PairDist cpr4PairWords 4 1 15 = true := by
  decide +kernel

theorem cpr4_ext_1_ok : checkExtExact 4 2 cpr4Tbl cpr4ExtWords 1 4 8 cpr4PreDist1 = true := by
  decide +kernel

theorem cpr4_ext_2_ok : checkExtExact 4 2 cpr4Tbl cpr4ExtWords 2 4 10 cpr4PreDist2 = true := by
  decide +kernel

theorem cpr4_ext_3_ok : checkExtExact 4 2 cpr4Tbl cpr4ExtWords 3 6 14 cpr4PreDist3 = true := by
  decide +kernel

/-! ### Certificates for `T4_1` (`n = 4`, `|Σ| = 3`) -/

def t41Tbl : List (List Nat) :=
  [
    [0, 1, 3, 2],
    [0, 2, 1, 1],
    [2, 1, 0, 3]
  ]

def t41FwdDist : List Nat :=
  [99, 11, 9, 5, 10, 6, 4, 1, 11, 7, 5, 2, 8, 99, 3, 0]

def t41PairDist : List Nat :=
  [0, 4, 3, 2, 4, 0, 5, 6, 3, 5, 0, 1, 2, 6, 1, 0]

def t41PairWords : List (List Nat) :=
  [
    [],
    [1, 0, 2, 1],
    [0, 2, 1],
    [2, 1],
    [1, 0, 2, 1],
    [],
    [2, 1, 0, 2, 1],
    [1, 2, 1, 0, 2, 1],
    [0, 2, 1],
    [2, 1, 0, 2, 1],
    [],
    [1],
    [2, 1],
    [0, 2, 1, 0, 2, 1],
    [1],
    []
  ]

def t41ExtWords : List (List Nat) :=
  [
    [],
    [2, 1, 1],
    [1],
    [1],
    [1, 1],
    [1, 1],
    [1],
    [1],
    [0, 1, 1],
    [0, 1, 1],
    [0, 1],
    [0, 1],
    [2, 0, 1, 1],
    [1, 2, 1, 2, 0, 1],
    [2, 0, 1],
    []
  ]

def t41PreDist1 : List Nat :=
  [1, 2, 2, 6, 1, 5, 7, 10, 0, 4, 8, 9, 3, 7, 8, 11]

def t41PreDist2 : List Nat :=
  [5, 2, 1, 3, 3, 2, 4, 7, 4, 1, 5, 6, 0, 4, 5, 8]

def t41PreDist3 : List Nat :=
  [9, 6, 5, 1, 7, 6, 2, 5, 8, 5, 3, 4, 4, 0, 3, 6]

theorem t41_fwd_ok : checkFwdDist 4 3 t41Tbl t41FwdDist = true := by
  decide +kernel

theorem t41_pairDist_ok : checkPairDist 4 3 t41Tbl t41PairDist = true := by
  decide +kernel

theorem t41_pairWords_ok : checkPairWords 4 3 t41Tbl t41PairWords = true := by
  decide +kernel

def t41SyncWord : List Nat := [1, 0, 2, 1, 2, 1, 0, 2, 1]
theorem t41_sync_ok : checkSyncExact 4 3 t41Tbl t41FwdDist 9 1 t41SyncWord = true := by
  decide +kernel

def t41RankWord4 : List Nat := []
theorem t41_rank_4_ok : checkRankExact 4 3 t41Tbl t41FwdDist 4 0 t41RankWord4 = true := by
  decide +kernel

def t41RankWord3 : List Nat := [1]
theorem t41_rank_3_ok : checkRankExact 4 3 t41Tbl t41FwdDist 3 1 t41RankWord3 = true := by
  decide +kernel

def t41RankWord2 : List Nat := [1, 0, 2, 1]
theorem t41_rank_2_ok : checkRankExact 4 3 t41Tbl t41FwdDist 2 4 t41RankWord2 = true := by
  decide +kernel

def t41RankWord1 : List Nat := [1, 0, 2, 1, 2, 1, 0, 2, 1]
theorem t41_rank_1_ok : checkRankExact 4 3 t41Tbl t41FwdDist 1 9 t41RankWord1 = true := by
  decide +kernel

def t41AvoidWord0 : List Nat := [1, 0, 2]
theorem t41_avoid_0_ok : checkAvoidExact 4 3 t41Tbl t41FwdDist 0 3 t41AvoidWord0 = true := by
  decide +kernel

def t41AvoidWord1 : List Nat := [1, 0, 2, 1, 2, 1]
theorem t41_avoid_1_ok : checkAvoidExact 4 3 t41Tbl t41FwdDist 1 6 t41AvoidWord1 = true := by
  decide +kernel

def t41AvoidWord2 : List Nat := [1, 0]
theorem t41_avoid_2_ok : checkAvoidExact 4 3 t41Tbl t41FwdDist 2 2 t41AvoidWord2 = true := by
  decide +kernel

def t41AvoidWord3 : List Nat := [1]
theorem t41_avoid_3_ok : checkAvoidExact 4 3 t41Tbl t41FwdDist 3 1 t41AvoidWord3 = true := by
  decide +kernel

theorem t41_comp_2_ok : checkCompExact 4 t41PairDist t41PairWords 2 6 10 = true := by
  decide +kernel

theorem t41_comp_3_ok : checkCompExact 4 t41PairDist t41PairWords 3 3 7 = true := by
  decide +kernel

theorem t41_comp_4_ok : checkCompExact 4 t41PairDist t41PairWords 4 1 15 = true := by
  decide +kernel

theorem t41_ext_1_ok : checkExtExact 4 3 t41Tbl t41ExtWords 1 3 8 t41PreDist1 = true := by
  decide +kernel

theorem t41_ext_2_ok : checkExtExact 4 3 t41Tbl t41ExtWords 2 4 12 t41PreDist2 = true := by
  decide +kernel

theorem t41_ext_3_ok : checkExtExact 4 3 t41Tbl t41ExtWords 3 6 13 t41PreDist3 = true := by
  decide +kernel

/-! ### Certificates for `T4_2` (`n = 4`, `|Σ| = 3`) -/

def t42Tbl : List (List Nat) :=
  [
    [0, 1, 3, 2],
    [2, 3, 0, 1],
    [3, 2, 0, 2]
  ]

def t42FwdDist : List Nat :=
  [99, 10, 11, 5, 9, 5, 7, 2, 10, 6, 8, 3, 4, 1, 4, 0]

def t42PairDist : List Nat :=
  [0, 6, 4, 3, 6, 0, 2, 1, 4, 2, 0, 5, 3, 1, 5, 0]

def t42PairWords : List (List Nat) :=
  [
    [],
    [1, 2, 2, 1, 0, 2],
    [2, 1, 0, 2],
    [1, 0, 2],
    [2, 2, 2, 1, 0, 2],
    [],
    [0, 2],
    [2],
    [0, 1, 0, 2],
    [0, 2],
    [],
    [2, 2, 1, 0, 2],
    [1, 0, 2],
    [2],
    [2, 0, 1, 0, 2],
    []
  ]

def t42ExtWords : List (List Nat) :=
  [
    [],
    [1, 2],
    [1, 0, 2],
    [1, 2],
    [2],
    [2],
    [1, 0, 2],
    [1, 2],
    [0, 2],
    [0, 2],
    [0, 1, 0, 2],
    [0, 1, 2],
    [2],
    [2],
    [1, 0, 1, 2],
    []
  ]

def t42PreDist1 : List Nat :=
  [1, 2, 0, 99, 2, 6, 4, 9, 1, 5, 3, 8, 99, 10, 7, 11]

def t42PreDist2 : List Nat :=
  [5, 1, 4, 99, 2, 3, 1, 6, 3, 2, 0, 5, 99, 7, 4, 8]

def t42PreDist3 : List Nat :=
  [10, 6, 9, 99, 7, 2, 4, 2, 8, 3, 5, 1, 99, 3, 0, 4]

theorem t42_fwd_ok : checkFwdDist 4 3 t42Tbl t42FwdDist = true := by
  decide +kernel

theorem t42_pairDist_ok : checkPairDist 4 3 t42Tbl t42PairDist = true := by
  decide +kernel

theorem t42_pairWords_ok : checkPairWords 4 3 t42Tbl t42PairWords = true := by
  decide +kernel

def t42SyncWord : List Nat := [2, 1, 0, 1, 2, 0, 1, 0, 2]
theorem t42_sync_ok : checkSyncExact 4 3 t42Tbl t42FwdDist 9 2 t42SyncWord = true := by
  decide +kernel

def t42RankWord4 : List Nat := []
theorem t42_rank_4_ok : checkRankExact 4 3 t42Tbl t42FwdDist 4 0 t42RankWord4 = true := by
  decide +kernel

def t42RankWord3 : List Nat := [2]
theorem t42_rank_3_ok : checkRankExact 4 3 t42Tbl t42FwdDist 3 1 t42RankWord3 = true := by
  decide +kernel

def t42RankWord2 : List Nat := [2, 1, 0, 2]
theorem t42_rank_2_ok : checkRankExact 4 3 t42Tbl t42FwdDist 2 4 t42RankWord2 = true := by
  decide +kernel

def t42RankWord1 : List Nat := [2, 1, 0, 1, 2, 0, 1, 0, 2]
theorem t42_rank_1_ok : checkRankExact 4 3 t42Tbl t42FwdDist 1 9 t42RankWord1 = true := by
  decide +kernel

def t42AvoidWord0 : List Nat := [2, 1, 0, 2]
theorem t42_avoid_0_ok : checkAvoidExact 4 3 t42Tbl t42FwdDist 0 4 t42AvoidWord0 = true := by
  decide +kernel

def t42AvoidWord1 : List Nat := [2]
theorem t42_avoid_1_ok : checkAvoidExact 4 3 t42Tbl t42FwdDist 1 1 t42AvoidWord1 = true := by
  decide +kernel

def t42AvoidWord2 : List Nat := [2, 1, 0]
theorem t42_avoid_2_ok : checkAvoidExact 4 3 t42Tbl t42FwdDist 2 3 t42AvoidWord2 = true := by
  decide +kernel

def t42AvoidWord3 : List Nat := [2, 1]
theorem t42_avoid_3_ok : checkAvoidExact 4 3 t42Tbl t42FwdDist 3 2 t42AvoidWord3 = true := by
  decide +kernel

theorem t42_comp_2_ok : checkCompExact 4 t42PairDist t42PairWords 2 6 3 = true := by
  decide +kernel

theorem t42_comp_3_ok : checkCompExact 4 t42PairDist t42PairWords 3 3 13 = true := by
  decide +kernel

theorem t42_comp_4_ok : checkCompExact 4 t42PairDist t42PairWords 4 1 15 = true := by
  decide +kernel

theorem t42_ext_1_ok : checkExtExact 4 3 t42Tbl t42ExtWords 1 3 2 t42PreDist1 = true := by
  decide +kernel

theorem t42_ext_2_ok : checkExtExact 4 3 t42Tbl t42ExtWords 2 4 10 t42PreDist2 = true := by
  decide +kernel

theorem t42_ext_3_ok : checkExtExact 4 3 t42Tbl t42ExtWords 3 4 14 t42PreDist3 = true := by
  decide +kernel

/-! ### Certificates for `Roman_R5` (`n = 5`, `|Σ| = 3`) -/

def roman5Tbl : List (List Nat) :=
  [
    [1, 0, 2, 3, 4],
    [2, 2, 0, 3, 4],
    [3, 1, 4, 0, 2]
  ]

def roman5FwdDist : List Nat :=
  [99, 17, 18, 15, 16, 9, 10, 8, 18, 13, 14, 99, 12, 7, 8, 99, 17, 11, 11, 9, 10, 4, 5, 3, 10, 6, 7, 99, 5, 1, 2, 0]

def roman5PairDist : List Nat :=
  [0, 1, 8, 3, 5, 1, 0, 7, 2, 6, 8, 7, 0, 4, 6, 3, 2, 4, 0, 9, 5, 6, 6, 9, 0]

def roman5PairWords : List (List Nat) :=
  [
    [],
    [1],
    [0, 2, 0, 2, 1, 0, 2, 1],
    [0, 2, 1],
    [2, 1, 0, 2, 1],
    [1],
    [],
    [2, 0, 2, 1, 0, 2, 1],
    [2, 1],
    [0, 2, 1, 0, 2, 1],
    [0, 2, 0, 2, 1, 0, 2, 1],
    [2, 0, 2, 1, 0, 2, 1],
    [],
    [1, 0, 2, 1],
    [1, 2, 1, 0, 2, 1],
    [0, 2, 1],
    [2, 1],
    [1, 0, 2, 1],
    [],
    [2, 0, 2, 0, 2, 1, 0, 2, 1],
    [2, 1, 0, 2, 1],
    [0, 2, 1, 0, 2, 1],
    [1, 2, 1, 0, 2, 1],
    [2, 0, 2, 0, 2, 1, 0, 2, 1],
    []
  ]

def roman5ExtWords : List (List Nat) :=
  [
    [],
    [1, 1],
    [0, 1, 1],
    [2, 0, 1, 1],
    [1],
    [1],
    [0, 1],
    [2, 0, 1, 1],
    [2, 1, 1],
    [1, 1],
    [0, 1, 1],
    [1, 2, 1, 1, 2, 0, 1],
    [1],
    [1],
    [0, 1],
    [2, 1, 2, 1, 2, 0, 1],
    [2, 1],
    [1, 1],
    [0, 1, 1],
    [2, 0, 1],
    [1],
    [1],
    [0, 1],
    [2, 0, 1],
    [2, 1],
    [1, 1],
    [0, 1, 1],
    [1, 2, 1, 2, 0, 1],
    [1],
    [1],
    [0, 1],
    []
  ]

def roman5PreDist1 : List Nat :=
  [3, 1, 2, 3, 2, 10, 9, 11, 0, 5, 4, 7, 6, 11, 10, 12, 3, 7, 8, 9, 8, 14, 15, 15, 11, 12, 12, 13, 13, 17, 16, 18]

def roman5PreDist2 : List Nat :=
  [5, 3, 4, 0, 1, 7, 6, 8, 2, 2, 1, 4, 3, 8, 7, 9, 2, 4, 5, 6, 5, 11, 12, 12, 8, 9, 9, 10, 10, 14, 13, 15]

def roman5PreDist3 : List Nat :=
  [10, 8, 9, 5, 5, 5, 4, 6, 7, 7, 6, 0, 1, 6, 5, 7, 4, 2, 3, 4, 3, 9, 10, 10, 6, 7, 7, 8, 8, 12, 11, 13]

def roman5PreDist4 : List Nat :=
  [17, 15, 16, 12, 12, 11, 11, 10, 14, 14, 13, 7, 8, 7, 6, 0, 11, 9, 10, 5, 6, 3, 4, 4, 10, 8, 9, 1, 2, 6, 5, 7]

theorem roman5_fwd_ok : checkFwdDist 5 3 roman5Tbl roman5FwdDist = true := by
  decide +kernel

theorem roman5_pairDist_ok : checkPairDist 5 3 roman5Tbl roman5PairDist = true := by
  decide +kernel

theorem roman5_pairWords_ok : checkPairWords 5 3 roman5Tbl roman5PairWords = true := by
  decide +kernel

def roman5SyncWord : List Nat := [1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 1, 2, 1, 0, 2, 1]
theorem roman5_sync_ok : checkSyncExact 5 3 roman5Tbl roman5FwdDist 16 2 roman5SyncWord = true := by
  decide +kernel

def roman5RankWord5 : List Nat := []
theorem roman5_rank_5_ok : checkRankExact 5 3 roman5Tbl roman5FwdDist 5 0 roman5RankWord5 = true := by
  decide +kernel

def roman5RankWord4 : List Nat := [1]
theorem roman5_rank_4_ok : checkRankExact 5 3 roman5Tbl roman5FwdDist 4 1 roman5RankWord4 = true := by
  decide +kernel

def roman5RankWord3 : List Nat := [1, 0, 2, 1]
theorem roman5_rank_3_ok : checkRankExact 5 3 roman5Tbl roman5FwdDist 3 4 roman5RankWord3 = true := by
  decide +kernel

def roman5RankWord2 : List Nat := [1, 0, 2, 1, 2, 1, 0, 2, 1]
theorem roman5_rank_2_ok : checkRankExact 5 3 roman5Tbl roman5FwdDist 2 9 roman5RankWord2 = true := by
  decide +kernel

def roman5RankWord1 : List Nat := [1, 0, 2, 1, 2, 1, 2, 0, 2, 1, 1, 2, 1, 0, 2, 1]
theorem roman5_rank_1_ok : checkRankExact 5 3 roman5Tbl roman5FwdDist 1 16 roman5RankWord1 = true := by
  decide +kernel

def roman5AvoidWord0 : List Nat := [1, 0]
theorem roman5_avoid_0_ok : checkAvoidExact 5 3 roman5Tbl roman5FwdDist 0 2 roman5AvoidWord0 = true := by
  decide +kernel

def roman5AvoidWord1 : List Nat := [1]
theorem roman5_avoid_1_ok : checkAvoidExact 5 3 roman5Tbl roman5FwdDist 1 1 roman5AvoidWord1 = true := by
  decide +kernel

def roman5AvoidWord2 : List Nat := [1, 0, 2, 1, 2, 1]
theorem roman5_avoid_2_ok : checkAvoidExact 5 3 roman5Tbl roman5FwdDist 2 6 roman5AvoidWord2 = true := by
  decide +kernel

def roman5AvoidWord3 : List Nat := [1, 0, 2]
theorem roman5_avoid_3_ok : checkAvoidExact 5 3 roman5Tbl roman5FwdDist 3 3 roman5AvoidWord3 = true := by
  decide +kernel

def roman5AvoidWord4 : List Nat := [1, 0, 2, 1, 2, 1, 2]
theorem roman5_avoid_4_ok : checkAvoidExact 5 3 roman5Tbl roman5FwdDist 4 7 roman5AvoidWord4 = true := by
  decide +kernel

theorem roman5_comp_2_ok : checkCompExact 5 roman5PairDist roman5PairWords 2 9 24 = true := by
  decide +kernel

theorem roman5_comp_3_ok : checkCompExact 5 roman5PairDist roman5PairWords 3 6 22 = true := by
  decide +kernel

theorem roman5_comp_4_ok : checkCompExact 5 roman5PairDist roman5PairWords 4 3 29 = true := by
  decide +kernel

theorem roman5_comp_5_ok : checkCompExact 5 roman5PairDist roman5PairWords 5 1 31 = true := by
  decide +kernel

theorem roman5_ext_1_ok : checkExtExact 5 3 roman5Tbl roman5ExtWords 1 3 8 roman5PreDist1 = true := by
  decide +kernel

theorem roman5_ext_2_ok : checkExtExact 5 3 roman5Tbl roman5ExtWords 2 4 3 roman5PreDist2 = true := by
  decide +kernel

theorem roman5_ext_3_ok : checkExtExact 5 3 roman5Tbl roman5ExtWords 3 7 11 roman5PreDist3 = true := by
  decide +kernel

theorem roman5_ext_4_ok : checkExtExact 5 3 roman5Tbl roman5ExtWords 4 7 15 roman5PreDist4 = true := by
  decide +kernel

/-! ### Certificates for `Kari_K6` (`n = 6`, `|Σ| = 2`) -/

def kari6Tbl : List (List Nat) :=
  [
    [1, 2, 0, 4, 5, 3],
    [0, 1, 5, 3, 2, 2]
  ]

def kari6FwdDist : List Nat :=
  [99, 26, 27, 18, 25, 17, 19, 11, 27, 18, 19, 10, 21, 13, 13, 5, 28, 22, 19, 14, 20, 14, 11, 6, 23, 17, 15, 11, 15, 9, 7, 2, 26, 18, 20, 12, 17, 9, 12, 4, 22, 14, 14, 6, 16, 10, 8, 1, 24, 16, 18, 10, 16, 8, 12, 3, 99, 99, 99, 99, 99, 99, 99, 0]

def kari6PairDist : List Nat :=
  [0, 7, 8, 8, 6, 9, 7, 0, 6, 11, 7, 5, 8, 6, 0, 4, 10, 9, 8, 11, 4, 0, 2, 3, 6, 7, 10, 2, 0, 1, 9, 5, 9, 3, 1, 0]

def kari6PairWords : List (List Nat) :=
  [
    [],
    [0, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 0, 1],
    [1, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 1, 0, 0, 1],
    [],
    [1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
    [1, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 0, 1],
    [0, 0, 1, 0, 1, 0, 0, 1],
    [1, 0, 1, 0, 0, 1],
    [],
    [1, 0, 0, 1],
    [0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 1, 0, 1, 0, 0, 1],
    [0, 1, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
    [1, 0, 0, 1],
    [],
    [0, 1],
    [0, 0, 1],
    [0, 0, 1, 0, 0, 1],
    [1, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1],
    [],
    [1],
    [1, 0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 0, 1],
    [0, 0, 1, 1, 0, 1, 0, 0, 1],
    [0, 0, 1],
    [1],
    []
  ]

def kari6ExtWords : List (List Nat) :=
  [
    [],
    [0, 1],
    [0, 0, 1],
    [0, 1],
    [1],
    [1],
    [1],
    [1],
    [0, 1, 1],
    [0, 1],
    [0, 1, 1],
    [0, 1],
    [1],
    [1],
    [1],
    [1],
    [0, 0, 1, 1],
    [0, 1],
    [0, 0, 1],
    [0, 1],
    [0, 0, 1, 1],
    [0, 1],
    [0, 0, 1],
    [0, 1],
    [0, 1, 1],
    [0, 1],
    [0, 1, 1],
    [0, 1],
    [0, 1, 1],
    [0, 1],
    [0, 1, 1],
    [0, 1],
    [1, 1],
    [1, 1],
    [1, 1],
    [1, 1],
    [1],
    [1],
    [1],
    [1],
    [1, 1],
    [1, 1],
    [1, 1],
    [1, 1],
    [1],
    [1],
    [1],
    [1],
    [0, 0, 1, 1],
    [0, 0, 1, 1],
    [0, 0, 1],
    [0, 0, 1],
    [0, 0, 1, 1],
    [0, 0, 1, 1],
    [0, 0, 1],
    [0, 0, 1],
    [1, 0, 1, 1, 0, 0, 1],
    [1, 0, 1, 0, 0, 1],
    [0, 1, 0, 1, 0, 0, 1],
    [1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 1, 0, 0, 1],
    [0, 0, 1, 0, 1, 0, 0, 1],
    [0, 1, 0, 1, 0, 0, 1],
    []
  ]

def kari6PreDist1 : List Nat :=
  [1, 5, 4, 10, 3, 11, 9, 17, 1, 12, 16, 20, 7, 16, 15, 23, 0, 9, 14, 18, 18, 17, 22, 25, 5, 11, 15, 19, 13, 19, 23, 26, 2, 17, 8, 16, 13, 21, 17, 24, 6, 16, 14, 24, 12, 20, 20, 27, 4, 12, 10, 18, 14, 22, 18, 25, 8, 15, 14, 22, 13, 21, 21, 28]

def kari6PreDist2 : List Nat :=
  [5, 3, 2, 6, 1, 7, 5, 13, 2, 8, 12, 16, 3, 12, 11, 19, 4, 5, 10, 14, 14, 13, 18, 21, 1, 7, 11, 15, 9, 15, 19, 22, 3, 13, 4, 12, 9, 17, 13, 20, 2, 12, 10, 20, 8, 16, 16, 23, 0, 8, 6, 14, 10, 18, 14, 21, 4, 11, 10, 18, 9, 17, 17, 24]

def kari6PreDist3 : List Nat :=
  [11, 4, 6, 4, 5, 5, 3, 11, 8, 6, 10, 14, 1, 10, 9, 17, 10, 3, 8, 12, 12, 11, 16, 19, 7, 5, 9, 13, 7, 13, 17, 20, 9, 11, 2, 10, 7, 15, 11, 18, 8, 10, 8, 18, 6, 14, 14, 21, 6, 6, 4, 12, 8, 16, 12, 19, 0, 9, 8, 16, 7, 15, 15, 22]

def kari6PreDist4 : List Nat :=
  [18, 11, 13, 6, 12, 6, 7, 4, 15, 10, 14, 7, 8, 3, 2, 10, 17, 10, 12, 5, 16, 4, 9, 12, 14, 9, 13, 6, 6, 6, 10, 13, 16, 15, 9, 3, 11, 8, 4, 11, 15, 14, 7, 11, 10, 7, 7, 14, 13, 5, 8, 5, 12, 9, 5, 12, 7, 2, 1, 9, 0, 8, 8, 15]

def kari6PreDist5 : List Nat :=
  [27, 20, 20, 12, 21, 13, 14, 7, 24, 17, 21, 13, 17, 9, 11, 3, 26, 19, 19, 11, 23, 13, 15, 5, 23, 16, 20, 12, 15, 7, 16, 6, 25, 22, 18, 12, 18, 14, 10, 4, 24, 21, 16, 17, 17, 13, 8, 7, 22, 14, 15, 6, 19, 15, 11, 5, 16, 8, 10, 2, 9, 0, 1, 8]

theorem kari6_fwd_ok : checkFwdDist 6 2 kari6Tbl kari6FwdDist = true := by
  decide +kernel

theorem kari6_pairDist_ok : checkPairDist 6 2 kari6Tbl kari6PairDist = true := by
  decide +kernel

theorem kari6_pairWords_ok : checkPairWords 6 2 kari6Tbl kari6PairWords = true := by
  decide +kernel

def kari6AvoidWord0 : List Nat := [1, 0, 0, 1, 0, 1, 0]
theorem kari6_avoid_0_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 0 7 kari6AvoidWord0 = true := by
  decide +kernel

def kari6AvoidWord1 : List Nat := [1, 0, 0, 1, 0, 1, 0, 0]
theorem kari6_avoid_1_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 1 8 kari6AvoidWord1 = true := by
  decide +kernel

def kari6AvoidWord2 : List Nat := [1, 0, 0, 1, 0, 1]
theorem kari6_avoid_2_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 2 6 kari6AvoidWord2 = true := by
  decide +kernel

def kari6AvoidWord3 : List Nat := [1, 0, 0]
theorem kari6_avoid_3_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 3 3 kari6AvoidWord3 = true := by
  decide +kernel

def kari6AvoidWord4 : List Nat := [1]
theorem kari6_avoid_4_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 4 1 kari6AvoidWord4 = true := by
  decide +kernel

def kari6AvoidWord5 : List Nat := [1, 0]
theorem kari6_avoid_5_ok : checkAvoidExact 6 2 kari6Tbl kari6FwdDist 5 2 kari6AvoidWord5 = true := by
  decide +kernel

theorem kari6_comp_2_ok : checkCompExact 6 kari6PairDist kari6PairWords 2 11 10 = true := by
  decide +kernel

theorem kari6_comp_3_ok : checkCompExact 6 kari6PairDist kari6PairWords 3 8 37 = true := by
  decide +kernel

theorem kari6_comp_4_ok : checkCompExact 6 kari6PairDist kari6PairWords 4 6 23 = true := by
  decide +kernel

theorem kari6_comp_5_ok : checkCompExact 6 kari6PairDist kari6PairWords 5 3 47 = true := by
  decide +kernel

theorem kari6_comp_6_ok : checkCompExact 6 kari6PairDist kari6PairWords 6 1 63 = true := by
  decide +kernel

theorem kari6_ext_1_ok : checkExtExact 6 2 kari6Tbl kari6ExtWords 1 4 16 kari6PreDist1 = true := by
  decide +kernel

theorem kari6_ext_2_ok : checkExtExact 6 2 kari6Tbl kari6ExtWords 2 4 48 kari6PreDist2 = true := by
  decide +kernel

theorem kari6_ext_3_ok : checkExtExact 6 2 kari6Tbl kari6ExtWords 3 7 56 kari6PreDist3 = true := by
  decide +kernel

theorem kari6_ext_4_ok : checkExtExact 6 2 kari6Tbl kari6ExtWords 4 8 60 kari6PreDist4 = true := by
  decide +kernel

theorem kari6_ext_5_ok : checkExtExact 6 2 kari6Tbl kari6ExtWords 5 8 61 kari6PreDist5 = true := by
  decide +kernel

end CernyAutomata.SmallProfilesCore
