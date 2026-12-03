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

private theorem b0 : checkPairs (0, 1) (1, 1) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 3, 3, 5, 3] = true := by
  decide +kernel

private theorem b1 : checkPairs (0, 1) (1, 2) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 3, 3, 5, 3] = true := by
  decide +kernel

private theorem b2 : checkPairs (0, 1) (1, 3) opts34 [0, 0, 1, 0, 0, 1, 0, 0, 2, 2, 2, 5, 9, 10, 6] = true := by
  decide +kernel

private theorem b3 : checkPairs (0, 1) (1, 4) opts34 [0, 0, 4, 0, 0, 3, 0, 0, 4, 2, 2, 10, 18, 5, 6] = true := by
  decide +kernel

private theorem b4 : checkPairs (0, 1) (2, 1) opts34 [4, 4, 5, 4, 4, 5, 4, 4, 10, 6, 6, 7, 7, 13, 7] = true := by
  decide +kernel

private theorem b5 : checkPairs (0, 1) (3, 1) opts34 [6, 6, 7, 5, 10, 5, 18, 9, 21, 6, 6, 7, 7, 13, 7] = true := by
  decide +kernel

private theorem b6 : checkPairs (0, 1) (4, 1) opts34 [7, 25, 7, 5, 21, 5, 41, 9, 10, 7, 12, 7, 7, 27, 7] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (0, 1)` (shard 1). -/
theorem sink5_shard_1 : ShardCovered (0, 1) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
