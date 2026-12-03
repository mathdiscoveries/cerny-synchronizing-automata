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

private theorem b0 : checkPairs (4, 0) (1, 1) opts34 [15, 113, 15, 19, 51, 19, 51, 49, 36, 15, 40, 15, 15, 42, 15] = true := by
  decide +kernel

private theorem b1 : checkPairs (4, 0) (1, 2) opts34 [11, 21, 11, 21, 85, 21, 169, 69, 36, 11, 21, 11, 11, 21, 11] = true := by
  decide +kernel

private theorem b2 : checkPairs (4, 0) (1, 3) opts34 [37, 149, 18, 9, 37, 9, 73, 35, 18, 21, 21, 21, 45, 42, 22] = true := by
  decide +kernel

private theorem b3 : checkPairs (4, 0) (1, 4) opts34 [85, 21, 36, 19, 137, 19, 69, 17, 36, 21, 21, 42, 90, 21, 22] = true := by
  decide +kernel

private theorem b4 : checkPairs (4, 0) (2, 1) opts34 [15, 24, 15, 24, 24, 27, 24, 24, 110, 15, 28, 15, 15, 119, 15] = true := by
  decide +kernel

private theorem b5 : checkPairs (4, 0) (3, 1) opts34 [15, 28, 15, 27, 108, 27, 108, 51, 221, 15, 28, 15, 15, 58, 15] = true := by
  decide +kernel

private theorem b6 : checkPairs (4, 0) (4, 1) opts34 [15, 57, 15, 27, 219, 27, 219, 51, 52, 15, 28, 15, 15, 119, 15] = true := by
  decide +kernel

end CernyAutomata.Sink5Cert

@[expose] public section

namespace CernyAutomata.Sink5Cert

/-- Certified 9-letter reset coverage for all 105 canonical 5-state binary sink tables
    with `p1 = (4, 0)` (shard 8). -/
theorem sink5_shard_8 : ShardCovered (4, 0) :=
  shardCovered_of_blocks
    (blockCovered_of_checkPairs b0)
    (blockCovered_of_checkPairs b1)
    (blockCovered_of_checkPairs b2)
    (blockCovered_of_checkPairs b3)
    (blockCovered_of_checkPairs b4)
    (blockCovered_of_checkPairs b5)
    (blockCovered_of_checkPairs b6)

end CernyAutomata.Sink5Cert
