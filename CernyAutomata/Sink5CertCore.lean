/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Zero-Mathlib Kernel Certificate Core for Canonical 5-State Binary Sink DFAs

Pure Lean 4 core evaluator and soundness combinators certifying that every one of the
`9 × 7 × 5 × 3 = 945` distance-ordered 5-state binary sink transition tables (where state `i`
lies at exact shortest-path distance `i` from sink `0`) admits a 9-letter reset word to `0`.
-/

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Single-letter transition on `{0, 1, 2, 3, 4}` for a canonical 5-state binary sink table
    with sink `0` and successor pairs `(δ_false, δ_true)` given by `p1, p2, p3, p4`. -/
def step5 (p1 p2 p3 p4 : Nat × Nat) (s : Nat) (c : Bool) : Nat :=
  match s with
  | 0 => 0
  | 1 => match c with | false => p1.1 | true => p1.2
  | 2 => match c with | false => p2.1 | true => p2.2
  | 3 => match c with | false => p3.1 | true => p3.2
  | _ => match c with | false => p4.1 | true => p4.2

/-- Evaluate the low `k` bits of bit-packed word `w : Nat` (LSB applied first) from state `s`. -/
def run5 (p1 p2 p3 p4 : Nat × Nat) (w : Nat) : Nat → Nat → Nat
  | 0, s => s
  | k + 1, s => run5 p1 p2 p3 p4 (w / 2) k (step5 p1 p2 p3 p4 s (w % 2 == 1))

/-- Verify that the 9-bit word `w` sends all five states `0, 1, 2, 3, 4` to sink `0`. -/
def checkOne (p1 p2 p3 p4 : Nat × Nat) (w : Nat) : Bool :=
  (run5 p1 p2 p3 p4 w 9 0 == 0) &&
  ((run5 p1 p2 p3 p4 w 9 1 == 0) &&
   ((run5 p1 p2 p3 p4 w 9 2 == 0) &&
    ((run5 p1 p2 p3 p4 w 9 3 == 0) &&
     (run5 p1 p2 p3 p4 w 9 4 == 0))))

/-- Allowed canonical successor pairs `(δ_false, δ_true)` at distance 1 from sink `0` (`9` pairs). -/
def opts1 : List (Nat × Nat) :=
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (2, 0), (3, 0), (4, 0)]

/-- Allowed canonical successor pairs `(δ_false, δ_true)` at distance 2 from sink `0` (`7` pairs). -/
def opts2 : List (Nat × Nat) :=
  [(1, 1), (1, 2), (1, 3), (1, 4), (2, 1), (3, 1), (4, 1)]

/-- Allowed canonical successor pairs `(δ_false, δ_true)` at distance 3 from sink `0` (`5` pairs). -/
def opts3 : List (Nat × Nat) :=
  [(2, 2), (2, 3), (2, 4), (3, 2), (4, 2)]

/-- Allowed canonical successor pairs `(δ_false, δ_true)` at distance 4 from sink `0` (`3` pairs). -/
def opts4 : List (Nat × Nat) :=
  [(3, 3), (3, 4), (4, 3)]

/-- All `5 × 3 = 15` canonical `(p3, p4)` pairs in `opts3 × opts4`. -/
def opts34 : List ((Nat × Nat) × (Nat × Nat)) :=
  [ ((2, 2), (3, 3)), ((2, 2), (3, 4)), ((2, 2), (4, 3)),
    ((2, 3), (3, 3)), ((2, 3), (3, 4)), ((2, 3), (4, 3)),
    ((2, 4), (3, 3)), ((2, 4), (3, 4)), ((2, 4), (4, 3)),
    ((3, 2), (3, 3)), ((3, 2), (3, 4)), ((3, 2), (4, 3)),
    ((4, 2), (3, 3)), ((4, 2), (3, 4)), ((4, 2), (4, 3)) ]

/-- Check a list of bit-packed 9-letter reset witnesses against a list of `(p3, p4)` pairs. -/
def checkPairs (p1 p2 : Nat × Nat) :
    List ((Nat × Nat) × (Nat × Nat)) → List Nat → Bool
  | [], [] => true
  | (p3, p4) :: rest, w :: ws => checkOne p1 p2 p3 p4 w && checkPairs p1 p2 rest ws
  | _, _ => false

/-- For fixed `(p1, p2)`, every `(p3, p4) ∈ opts34` admits a 9-letter reset word to `0`. -/
def BlockCovered (p1 p2 : Nat × Nat) : Prop :=
  ∀ p3 p4, (p3, p4) ∈ opts34 → ∃ w : Nat, checkOne p1 p2 p3 p4 w = true

/-- For fixed `p1`, every `p2 ∈ opts2` and `(p3, p4) ∈ opts34` admits a 9-letter reset word to `0`. -/
def ShardCovered (p1 : Nat × Nat) : Prop :=
  ∀ p2, p2 ∈ opts2 → BlockCovered p1 p2

/-- Soundness of `checkPairs`: every pair in `ps` receives a verified witness from `ws`. -/
theorem checkPairs_sound (p1 p2 : Nat × Nat) :
    ∀ (ps : List ((Nat × Nat) × (Nat × Nat))) (ws : List Nat),
      checkPairs p1 p2 ps ws = true →
      ∀ p3 p4, (p3, p4) ∈ ps → ∃ w : Nat, checkOne p1 p2 p3 p4 w = true
  | [], [], _, _, _, hmem => by cases hmem
  | [], _ :: _, h, _, _, _ => by simp only [checkPairs] at h; cases h
  | _ :: _, [], h, _, _, _ => by simp only [checkPairs] at h; cases h
  | (q3, q4) :: rest, w :: ws, h, p3, p4, hmem => by
    simp only [checkPairs, Bool.and_eq_true] at h
    cases List.mem_cons.mp hmem with
    | inl heq =>
      have h3 : p3 = q3 := congrArg Prod.fst heq
      have h4 : p4 = q4 := congrArg Prod.snd heq
      subst h3
      subst h4
      exact ⟨w, h.1⟩
    | inr htail =>
      exact checkPairs_sound p1 p2 rest ws h.2 p3 p4 htail

/-- Lift a passing `checkPairs` certificate on `opts34` to `BlockCovered`. -/
theorem blockCovered_of_checkPairs {p1 p2 : Nat × Nat} {ws : List Nat}
    (h : checkPairs p1 p2 opts34 ws = true) : BlockCovered p1 p2 :=
  checkPairs_sound p1 p2 opts34 ws h

/-- Combine the 7 `opts2` block certificates for a fixed `p1` into `ShardCovered p1`. -/
theorem shardCovered_of_blocks {p1 : Nat × Nat}
    (h0 : BlockCovered p1 (1, 1)) (h1 : BlockCovered p1 (1, 2))
    (h2 : BlockCovered p1 (1, 3)) (h3 : BlockCovered p1 (1, 4))
    (h4 : BlockCovered p1 (2, 1)) (h5 : BlockCovered p1 (3, 1))
    (h6 : BlockCovered p1 (4, 1)) : ShardCovered p1 := by
  intro p2 hp2
  unfold opts2 at hp2
  cases List.mem_cons.mp hp2 with
  | inl h => subst h; exact h0
  | inr hp2 =>
    cases List.mem_cons.mp hp2 with
    | inl h => subst h; exact h1
    | inr hp2 =>
      cases List.mem_cons.mp hp2 with
      | inl h => subst h; exact h2
      | inr hp2 =>
        cases List.mem_cons.mp hp2 with
        | inl h => subst h; exact h3
        | inr hp2 =>
          cases List.mem_cons.mp hp2 with
          | inl h => subst h; exact h4
          | inr hp2 =>
            cases List.mem_cons.mp hp2 with
            | inl h => subst h; exact h5
            | inr hp2 =>
              cases List.mem_cons.mp hp2 with
              | inl h => subst h; exact h6
              | inr hp2 => cases hp2

end CernyAutomata.Sink5Cert
