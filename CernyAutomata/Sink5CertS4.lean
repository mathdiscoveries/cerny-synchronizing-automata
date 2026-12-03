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

private theorem b0 : checkPairs (0, 4) (1, 1) opts34 [0, 0, 8, 0, 0, 5, 0, 0, 5, 4, 4, 12, 12, 11, 12] = true := by
  decide +kernel

private theorem b1 : checkPairs (0, 4) (1, 2) opts34 [0, 0, 3, 0, 0, 3, 0, 0, 8, 4, 4, 7, 7, 17, 7] = true := by
  decide +kernel

private theorem b2 : checkPairs (0, 4) (1, 3) opts34 [0, 0, 3, 0, 0, 3, 0, 0, 5, 4, 4, 19, 19, 34, 12] = true := by
  decide +kernel

private theorem b3 : checkPairs (0, 4) (1, 4) opts34 [0, 0, 6, 0, 0, 3, 0, 0, 8, 4, 4, 36, 36, 11, 12] = true := by
  decide +kernel

private theorem b4 : checkPairs (0, 4) (2, 1) opts34 [4, 4, 10, 4, 4, 10, 4, 4, 10, 10, 10, 42, 82, 21, 58] = true := by
  decide +kernel

private theorem b5 : checkPairs (0, 4) (3, 1) opts34 [18, 9, 74, 10, 10, 10, 18, 9, 21, 6, 6, 26, 54, 13, 28] = true := by
  decide +kernel

private theorem b6 : checkPairs (0, 4) (4, 1) opts34 [42, 19, 10, 10, 21, 10, 41, 9, 10, 12, 12, 118, 50, 27, 14] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (0, 4)` (shard 4). -/
theorem sink5_shard_4 : ShardCovered (0, 4) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
