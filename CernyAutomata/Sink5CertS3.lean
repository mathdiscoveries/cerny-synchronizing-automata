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

private theorem b0 : checkPairs (0, 3) (1, 1) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 4, 4, 6, 6, 52, 6] = true := by
  decide +kernel

private theorem b1 : checkPairs (0, 3) (1, 2) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 3, 4, 3, 3, 27, 3] = true := by
  decide +kernel

private theorem b2 : checkPairs (0, 3) (1, 3) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 4, 4, 9, 9, 68, 6] = true := by
  decide +kernel

private theorem b3 : checkPairs (0, 3) (1, 4) opts34 [0, 0, 4, 0, 0, 3, 0, 0, 4, 4, 4, 18, 18, 23, 6] = true := by
  decide +kernel

private theorem b4 : checkPairs (0, 3) (2, 1) opts34 [4, 4, 5, 4, 4, 5, 4, 4, 10, 10, 10, 21, 41, 42, 58] = true := by
  decide +kernel

private theorem b5 : checkPairs (0, 3) (3, 1) opts34 [18, 18, 37, 5, 10, 5, 18, 18, 21, 6, 6, 13, 54, 26, 28] = true := by
  decide +kernel

private theorem b6 : checkPairs (0, 3) (4, 1) opts34 [21, 178, 10, 5, 21, 5, 41, 18, 10, 12, 12, 118, 25, 54, 14] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (0, 3)` (shard 3). -/
theorem sink5_shard_3 : ShardCovered (0, 3) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
