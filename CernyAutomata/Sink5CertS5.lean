/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata.Sink5CertCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CernyAutomata.Sink5Cert

private theorem b0 : checkPairs (1, 0) (1, 1) opts34 [8, 8, 9, 8, 8, 9, 8, 8, 18, 10, 10, 11, 11, 21, 11] = true := by
  decide +kernel

private theorem b1 : checkPairs (1, 0) (1, 2) opts34 [8, 8, 9, 8, 8, 9, 8, 8, 18, 10, 10, 11, 11, 21, 11] = true := by
  decide +kernel

private theorem b2 : checkPairs (1, 0) (1, 3) opts34 [8, 8, 9, 8, 8, 9, 8, 8, 18, 10, 10, 21, 41, 42, 22] = true := by
  decide +kernel

private theorem b3 : checkPairs (1, 0) (1, 4) opts34 [8, 8, 36, 8, 8, 19, 8, 8, 36, 10, 10, 42, 82, 21, 22] = true := by
  decide +kernel

private theorem b4 : checkPairs (1, 0) (2, 1) opts34 [12, 12, 13, 12, 12, 13, 12, 12, 26, 14, 14, 15, 15, 29, 15] = true := by
  decide +kernel

private theorem b5 : checkPairs (1, 0) (3, 1) opts34 [14, 14, 15, 13, 26, 13, 50, 25, 53, 14, 14, 15, 15, 29, 15] = true := by
  decide +kernel

private theorem b6 : checkPairs (1, 0) (4, 1) opts34 [15, 57, 15, 13, 53, 13, 105, 25, 26, 15, 28, 15, 15, 59, 15] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (1, 0)` (shard 5). -/
theorem sink5_shard_5 : ShardCovered (1, 0) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
