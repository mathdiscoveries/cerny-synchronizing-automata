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

private theorem b0 : checkPairs (0, 2) (1, 1) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 3, 3, 5, 3] = true := by
  decide +kernel

private theorem b1 : checkPairs (0, 2) (1, 2) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 3, 3, 5, 3] = true := by
  decide +kernel

private theorem b2 : checkPairs (0, 2) (1, 3) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 5, 9, 10, 12] = true := by
  decide +kernel

private theorem b3 : checkPairs (0, 2) (1, 4) opts34 [0, 0, 4, 0, 0, 4, 0, 0, 4, 2, 2, 10, 18, 5, 12] = true := by
  decide +kernel

private theorem b4 : checkPairs (0, 2) (2, 1) opts34 [4, 4, 5, 4, 4, 5, 4, 4, 10, 10, 10, 11, 11, 21, 14] = true := by
  decide +kernel

private theorem b5 : checkPairs (0, 2) (3, 1) opts34 [18, 9, 19, 10, 10, 10, 18, 9, 42, 6, 6, 13, 27, 13, 28] = true := by
  decide +kernel

private theorem b6 : checkPairs (0, 2) (4, 1) opts34 [21, 77, 10, 10, 42, 10, 82, 18, 10, 12, 12, 59, 25, 54, 14] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (0, 2)` (shard 2). -/
theorem sink5_shard_2 : ShardCovered (0, 2) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
