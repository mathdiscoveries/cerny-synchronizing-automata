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

private theorem b0 : checkPairs (3, 0) (1, 1) opts34 [14, 14, 15, 25, 25, 25, 25, 17, 201, 10, 10, 15, 15, 21, 15] = true := by
  decide +kernel

private theorem b1 : checkPairs (3, 0) (1, 2) opts34 [10, 10, 11, 21, 42, 21, 86, 81, 85, 10, 10, 11, 11, 21, 11] = true := by
  decide +kernel

private theorem b2 : checkPairs (3, 0) (1, 3) opts34 [41, 82, 41, 9, 18, 9, 73, 35, 37, 10, 10, 21, 41, 42, 45] = true := by
  decide +kernel

private theorem b3 : checkPairs (3, 0) (1, 4) opts34 [42, 21, 329, 19, 145, 19, 34, 17, 73, 10, 10, 42, 82, 21, 45] = true := by
  decide +kernel

private theorem b4 : checkPairs (3, 0) (2, 1) opts34 [12, 12, 15, 12, 12, 25, 12, 12, 100, 14, 14, 15, 15, 29, 15] = true := by
  decide +kernel

private theorem b5 : checkPairs (3, 0) (3, 1) opts34 [14, 14, 15, 27, 54, 27, 50, 25, 443, 14, 14, 15, 15, 29, 15] = true := by
  decide +kernel

private theorem b6 : checkPairs (3, 0) (4, 1) opts34 [15, 57, 15, 27, 109, 27, 101, 25, 104, 15, 28, 15, 15, 59, 15] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (3, 0)` (shard 7). -/
theorem sink5_shard_7 : ShardCovered (3, 0) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
