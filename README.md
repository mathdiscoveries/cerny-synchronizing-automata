# Explicit Finite-State Bounds, Linear-Algebraic Parity Sharpenings, and Exact Compression Laws for Synchronizing Automata

Lean 4 + Mathlib formalization (`CernyAutomata`, `82` compared theorems, `348` audited public declarations across `12` library modules + `11` zero-Mathlib kernel certificate shards / `28` `.lean` files / `16,342` lines, `215` Sanity declarations [`49` non-vacuity witnesses matching `50/50` binder-bearing compared theorems, `86` positive tests, `80` negative tests], `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/cerny-synchronizing-automata
- **Repository:** https://github.com/mathdiscoveries/cerny-synchronizing-automata
- **License:** Apache-2.0

## Scope

- **Pure-kernel Lean 4 + Mathlib theorems (`82` compared theorems; `12` of `16` revised headline claims closed unconditionally + `1` of `16` conditional on atomic Frankl 1982; itemized in `BARRIERS.md` and `CernyAutomata/fidelity.json`):** Primal-dual SOS barriers for `8257/49923`, exact Pin-Frankl crossovers (`n = 159`, `724`, `1101`) and `n = 1000` un-capped dual refutation, unconditional Szykula (2018) Lemma 2 (`szykula_lemma2`), de-bundled DFA-to-corank-profile bridge (`as24_dfa_bound_all_n`, `as24_sinkfree_dfa_bound_ge_159`, `pin_frankl_dfa_bound`), `Q`-RREF pivot bounds, `2^m` complement-sum parity sharpening, automaton-level pseudo-Eulerian reset and strongly connected avoiding bounds, exact `C_n`/`W_n` compression/extension/Frobenius laws, Rystsov sink bounds and extremal witness, universal binary sink maxima for `n = 2, 3, 4, 5` (`max rt = 1, 3, 6, 9`), complete exact profiles for all eight sporadic extremals (`B_3`, `T_{3,1}`, `T_{3,2}`, `CPR_4`, `T_{4,1}`, `T_{4,2}`, `R_5`, `K_6`, `n = 3..6`), and 7 finite extremal DFA witnesses.
- **Narrowed atomic external interface (`FranklSubsetCompBound`, plus `PinRank3Bound` for `pin_frankl_dfa_bound`):** Szykula (2018) Lemma 2 and all DFA-to-profile glue are proved directly in Lean 4; the unified DFA-level universal cubic bound `as24_dfa_bound_all_n` (all `n >= 1`) and `as24_sinkfree_dfa_bound_ge_159` (`n >= 159`) depend solely on the single atomic external published theorem `FranklSubsetCompBound` (Frankl 1982), while `PinRank3Bound` (Pin 1983, `lambda_3 <= 9` for `n >= 4`) is used solely in `pin_frankl_dfa_bound`, the intermediate profile theorem `as24_theorem_1_2_all_n` is closed, and all synchronizing sink DFAs (`n >= 2`) are proved unconditionally.
- **Outside-Lean certificates (`3` of `16` revised headline claims, archived at https://mathdiscoveries.org/results/cerny-synchronizing-automata):** Discrete finite-`n` LP and telescoping scans, the arbitrary-alphabet full `n = 3` reset-threshold distribution across all `11,193,343` orbits and exhaustive `n = 4` upper tail `rt >= 8`, and exhaustive small-`n` canonical orbit censuses (avoiding `n <= 5`, Eulerian `n <= 6`, general binary `n <= 5`) remain deterministic zero-float Python certificates outside this Lean repository; binary sink orbit multiplicities remain outside both Lean and the companion reproduction script (which checks only the maxima `1, 3, 6, 9` and `sink6Witness`, all proved in Lean 4), and circular/orientable/monotonic curves are finite evaluations of published bounds (see `BARRIERS.md`).

## Build and Check

```bash
lake build
```

## Prior Work and Antecedents

- **Peter Frankl**, *"An extremal problem for two families of sets"* (`https://doi.org/10.1016/S0195-6698(82)80025-5`) — Abstract and survey accounts consulted; full text not read locally. Establishes the skew set-pair theorem yielding the quadratic subset-compression bound abstracted as the atomic hypothesis FranklSubsetCompBound.
- **Jean-Eric Pin**, *"On two combinatorial problems arising from automata theory"* (`https://doi.org/10.1016/S0304-0208(08)73432-7`) — Abstract and survey accounts consulted; full text not read locally. Establishes the rank-3 compression bound (n >= 4, length <= 9) abstracted as the atomic hypothesis PinRank3Bound (used solely in pin_frankl_dfa_bound).
- **Igor K. Rystsov**, *"Reset words for commutative and solvable automata"* (`https://doi.org/10.1016/S0304-3975(96)00136-3`) — Abstract and survey accounts consulted; full text not read locally. Establishes the sharp n(n - 1)/2 reset threshold and (n - 1)-letter extremal witness for synchronizing automata with a sink state independently proved here.
- **Marek Szykula**, *"Improving the upper bound on the length of the shortest reset word"* (`https://doi.org/10.4230/LIPIcs.STACS.2018.56`) — Full text consulted. Introduces Lemma 2 (proved unconditionally here), the Lemma 3 inequality, Theorem 11 closed-form cubic bound, and Corollary 5 avoiding bound sharpened here.
- **Yaroslav Shitov**, *"An improvement to a recent upper bound for synchronizing words of finite automata"* (`https://doi.org/10.25596/jalc-2019-367`) — Full text consulted. Establishes the leading asymptotic cubic constant 8257/49923 whose primal-dual SOS barrier and explicit +(1/5) n^2 remainder are proved here.
- **Marek Szykula**, *"Synchronizing Automata: Open Problems"* (`https://doi.org/10.4204/EPTCS.451.3`) — Full text consulted. Presents multi-subset initialization and backward tournament elimination sharpened by the Q-RREF pivot and power-of-two parity theorems here.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Pure-kernel Lean 4 checking and Palomar Comparator verification (`82/82` compared theorems) passed; automated semantic-fidelity records are shipped in `CernyAutomata/fidelity.json` (bound via `CernyAutomata/receipt.json`), and the companion paper and external computational certificates are archived at https://mathdiscoveries.org/results/cerny-synchronizing-automata; this package has not yet been submitted to the external Palomar Registry.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
