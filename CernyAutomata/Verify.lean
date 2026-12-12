/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
Generated and checked by AI systems.
-/
module

public import CernyAutomata

/-!
# Pure-Kernel Axiom & Signature Verification Audit for `CernyAutomata`

Audits `353` explicitly queried named declarations across the 14 library modules of
`CernyAutomata` (not an exhaustive listing of every public declaration: the decidability
instance `instDecidableIsPow2Ge4` is present in `Challenge.lean` and omitted from
`Verify.lean`'s direct queries [checked transitively via `eulerianBoundPow2`], while the
supporting zero-Mathlib certificate modules `Sink5CertCore`/`Sink5CertS0`–`S8` and
`SmallProfilesCore` are kernel-checked as dependencies through `Solution.lean` rather than
exposed in `Challenge.lean`).
Every audited declaration must depend solely on `{propext, Classical.choice, Quot.sound}` — zero `sorryAx`/`native_decide`.
-/

/-! ## Module `CernyAutomata.Basic` (69 declarations) -/
#check @CernyAutomata.DFA
#check @CernyAutomata.evalWord
#check @CernyAutomata.evalWord_nil
#check @CernyAutomata.evalWord_cons
#check @CernyAutomata.evalWord_singleton
#check @CernyAutomata.evalWord_append
#check @CernyAutomata.imgSet
#check @CernyAutomata.mem_imgSet
#check @CernyAutomata.imgSet_nil
#check @CernyAutomata.imgSet_append
#check @CernyAutomata.imgSet_cons
#check @CernyAutomata.card_imgSet_le
#check @CernyAutomata.imgSet_mono
#check @CernyAutomata.preimgSet
#check @CernyAutomata.mem_preimgSet
#check @CernyAutomata.preimgSet_nil
#check @CernyAutomata.preimgSet_append
#check @CernyAutomata.preimgSet_cons
#check @CernyAutomata.preimgSet_mono
#check @CernyAutomata.card_preimgSet_eq_card_of_bijective
#check @CernyAutomata.IsSyncWord
#check @CernyAutomata.isSyncWord_iff_exists_unique_target
#check @CernyAutomata.IsSynchronizing
#check @CernyAutomata.HasResetThresholdAtMost
#check @CernyAutomata.HasExactResetThreshold
#check @CernyAutomata.IsAvoidWord
#check @CernyAutomata.HasExactAvoidingThreshold
#check @CernyAutomata.HasExactRankThreshold
#check @CernyAutomata.IsCompWord
#check @CernyAutomata.isCompWord_iff_exists_pair
#check @CernyAutomata.IsExtWord
#check @CernyAutomata.IsSinkState
#check @CernyAutomata.evalWord_sink
#check @CernyAutomata.IsEulerian
#check @CernyAutomata.CernyDFA
#check @CernyAutomata.cerny_eval_b_pow
#check @CernyAutomata.cerny_eval_b_pred
#check @CernyAutomata.cernyBlock
#check @CernyAutomata.cernySyncWord
#check @CernyAutomata.cernyBlock_length
#check @CernyAutomata.cernySyncWord_length
#check @CernyAutomata.cerny_block_step
#check @CernyAutomata.cerny_blocks_iter
#check @CernyAutomata.cernySyncWord_isSyncWord
#check @CernyAutomata.cerny_upper_bound
#check @CernyAutomata.WielandtDFA
#check @CernyAutomata.wielandt_eval_b_pow
#check @CernyAutomata.wielandtBlock
#check @CernyAutomata.wielandtSyncWord
#check @CernyAutomata.wielandtBlock_length
#check @CernyAutomata.wielandtSyncWord_length
#check @CernyAutomata.wielandt_block_step
#check @CernyAutomata.wielandt_blocks_iter
#check @CernyAutomata.wielandtSyncWord_isSyncWord
#check @CernyAutomata.wielandt_upper_bound
#check @CernyAutomata.sink_reachable_from_all
#check @CernyAutomata.rystsov_sink_compress
#check @CernyAutomata.rystsov_sink_reset_threshold_le
#check @CernyAutomata.RystsovSinkDFA
#check @CernyAutomata.rystsovSinkDFA_isSinkState_zero
#check @CernyAutomata.rystsovSinkDFA_potential_step
#check @CernyAutomata.rystsovSinkDFA_potential_word
#check @CernyAutomata.rystsovSweep
#check @CernyAutomata.rystsovSweep_length
#check @CernyAutomata.rystsovSweep_on_high
#check @CernyAutomata.rystsovSyncWordAux
#check @CernyAutomata.rystsovSyncWordAux_length
#check @CernyAutomata.rystsovSyncWordAux_effect
#check @CernyAutomata.rystsovSinkDFA_exact_rt
#print axioms CernyAutomata.DFA
#print axioms CernyAutomata.evalWord
#print axioms CernyAutomata.evalWord_nil
#print axioms CernyAutomata.evalWord_cons
#print axioms CernyAutomata.evalWord_singleton
#print axioms CernyAutomata.evalWord_append
#print axioms CernyAutomata.imgSet
#print axioms CernyAutomata.mem_imgSet
#print axioms CernyAutomata.imgSet_nil
#print axioms CernyAutomata.imgSet_append
#print axioms CernyAutomata.imgSet_cons
#print axioms CernyAutomata.card_imgSet_le
#print axioms CernyAutomata.imgSet_mono
#print axioms CernyAutomata.preimgSet
#print axioms CernyAutomata.mem_preimgSet
#print axioms CernyAutomata.preimgSet_nil
#print axioms CernyAutomata.preimgSet_append
#print axioms CernyAutomata.preimgSet_cons
#print axioms CernyAutomata.preimgSet_mono
#print axioms CernyAutomata.card_preimgSet_eq_card_of_bijective
#print axioms CernyAutomata.IsSyncWord
#print axioms CernyAutomata.isSyncWord_iff_exists_unique_target
#print axioms CernyAutomata.IsSynchronizing
#print axioms CernyAutomata.HasResetThresholdAtMost
#print axioms CernyAutomata.HasExactResetThreshold
#print axioms CernyAutomata.IsAvoidWord
#print axioms CernyAutomata.HasExactAvoidingThreshold
#print axioms CernyAutomata.HasExactRankThreshold
#print axioms CernyAutomata.IsCompWord
#print axioms CernyAutomata.isCompWord_iff_exists_pair
#print axioms CernyAutomata.IsExtWord
#print axioms CernyAutomata.IsSinkState
#print axioms CernyAutomata.evalWord_sink
#print axioms CernyAutomata.IsEulerian
#print axioms CernyAutomata.CernyDFA
#print axioms CernyAutomata.cerny_eval_b_pow
#print axioms CernyAutomata.cerny_eval_b_pred
#print axioms CernyAutomata.cernyBlock
#print axioms CernyAutomata.cernySyncWord
#print axioms CernyAutomata.cernyBlock_length
#print axioms CernyAutomata.cernySyncWord_length
#print axioms CernyAutomata.cerny_block_step
#print axioms CernyAutomata.cerny_blocks_iter
#print axioms CernyAutomata.cernySyncWord_isSyncWord
#print axioms CernyAutomata.cerny_upper_bound
#print axioms CernyAutomata.WielandtDFA
#print axioms CernyAutomata.wielandt_eval_b_pow
#print axioms CernyAutomata.wielandtBlock
#print axioms CernyAutomata.wielandtSyncWord
#print axioms CernyAutomata.wielandtBlock_length
#print axioms CernyAutomata.wielandtSyncWord_length
#print axioms CernyAutomata.wielandt_block_step
#print axioms CernyAutomata.wielandt_blocks_iter
#print axioms CernyAutomata.wielandtSyncWord_isSyncWord
#print axioms CernyAutomata.wielandt_upper_bound
#print axioms CernyAutomata.sink_reachable_from_all
#print axioms CernyAutomata.rystsov_sink_compress
#print axioms CernyAutomata.rystsov_sink_reset_threshold_le
#print axioms CernyAutomata.RystsovSinkDFA
#print axioms CernyAutomata.rystsovSinkDFA_isSinkState_zero
#print axioms CernyAutomata.rystsovSinkDFA_potential_step
#print axioms CernyAutomata.rystsovSinkDFA_potential_word
#print axioms CernyAutomata.rystsovSweep
#print axioms CernyAutomata.rystsovSweep_length
#print axioms CernyAutomata.rystsovSweep_on_high
#print axioms CernyAutomata.rystsovSyncWordAux
#print axioms CernyAutomata.rystsovSyncWordAux_length
#print axioms CernyAutomata.rystsovSyncWordAux_effect
#print axioms CernyAutomata.rystsovSinkDFA_exact_rt

/-! ## Module `CernyAutomata.PrimalDualBarrier` (34 declarations) -/
#check @CernyAutomata.shitovConst
#check @CernyAutomata.shitovG
#check @CernyAutomata.shitovX0
#check @CernyAutomata.shitovH
#check @CernyAutomata.shitovConst_eq_display_B
#check @CernyAutomata.shitovConst_eq_unreduced
#check @CernyAutomata.shitovH_eq
#check @CernyAutomata.charter_typo_ne_shitovConst
#check @CernyAutomata.shitov_gcd_unreduced
#check @CernyAutomata.cubicEnvelope
#check @CernyAutomata.cubicEnvelope_sos_identity
#check @CernyAutomata.cubicEnvelope_le_shitovConst
#check @CernyAutomata.cubicEnvelope_eq_shitovConst_iff
#check @CernyAutomata.primalLam
#check @CernyAutomata.lemma3Upper
#check @CernyAutomata.lemma3Lower
#check @CernyAutomata.lemma3Bound
#check @CernyAutomata.lemma3_upper_sos_identity
#check @CernyAutomata.lemma3_upper_ge_half_sq
#check @CernyAutomata.lemma3_lower_gt_half_sq
#check @CernyAutomata.lemma3_barrier_all_z
#check @CernyAutomata.primalS
#check @CernyAutomata.primalPrefixTS
#check @CernyAutomata.primalPhi
#check @CernyAutomata.primalCubicRatio
#check @CernyAutomata.primalS_nonneg
#check @CernyAutomata.primalS_sum_le_rho
#check @CernyAutomata.primalPrefixTS_lt_gamma
#check @CernyAutomata.primalPrefixTS_ge_gamma
#check @CernyAutomata.sum_range_sq_rat
#check @CernyAutomata.primalPhi_closed_form
#check @CernyAutomata.primalCubicRatio_closed_form
#check @CernyAutomata.primalCubicRatio_k20
#check @CernyAutomata.primalCubicRatio_approaches_shitovConst
#print axioms CernyAutomata.shitovConst
#print axioms CernyAutomata.shitovG
#print axioms CernyAutomata.shitovX0
#print axioms CernyAutomata.shitovH
#print axioms CernyAutomata.shitovConst_eq_display_B
#print axioms CernyAutomata.shitovConst_eq_unreduced
#print axioms CernyAutomata.shitovH_eq
#print axioms CernyAutomata.charter_typo_ne_shitovConst
#print axioms CernyAutomata.shitov_gcd_unreduced
#print axioms CernyAutomata.cubicEnvelope
#print axioms CernyAutomata.cubicEnvelope_sos_identity
#print axioms CernyAutomata.cubicEnvelope_le_shitovConst
#print axioms CernyAutomata.cubicEnvelope_eq_shitovConst_iff
#print axioms CernyAutomata.primalLam
#print axioms CernyAutomata.lemma3Upper
#print axioms CernyAutomata.lemma3Lower
#print axioms CernyAutomata.lemma3Bound
#print axioms CernyAutomata.lemma3_upper_sos_identity
#print axioms CernyAutomata.lemma3_upper_ge_half_sq
#print axioms CernyAutomata.lemma3_lower_gt_half_sq
#print axioms CernyAutomata.lemma3_barrier_all_z
#print axioms CernyAutomata.primalS
#print axioms CernyAutomata.primalPrefixTS
#print axioms CernyAutomata.primalPhi
#print axioms CernyAutomata.primalCubicRatio
#print axioms CernyAutomata.primalS_nonneg
#print axioms CernyAutomata.primalS_sum_le_rho
#print axioms CernyAutomata.primalPrefixTS_lt_gamma
#print axioms CernyAutomata.primalPrefixTS_ge_gamma
#print axioms CernyAutomata.sum_range_sq_rat
#print axioms CernyAutomata.primalPhi_closed_form
#print axioms CernyAutomata.primalCubicRatio_closed_form
#print axioms CernyAutomata.primalCubicRatio_k20
#print axioms CernyAutomata.primalCubicRatio_approaches_shitovConst

/-! ## Module `CernyAutomata.ThreeRegimeQuadratic` (57 declarations) -/
#check @CernyAutomata.pinFrankl
#check @CernyAutomata.as24ClosedRat
#check @CernyAutomata.as24ClosedPoly
#check @CernyAutomata.threeRegimeClosedPoly
#check @CernyAutomata.szykulaPoly
#check @CernyAutomata.oneSixthPoly
#check @CernyAutomata.as24ClosedRat_eq_div
#check @CernyAutomata.floor_as24ClosedRat
#check @CernyAutomata.nat_le_as24ClosedPoly_of_rat_le
#check @CernyAutomata.six_dvd_cube_sub
#check @CernyAutomata.as24_crossover_158_159
#check @CernyAutomata.as24_small_ge_pinFrankl
#check @CernyAutomata.as24_lt_pinFrankl_ge_159
#check @CernyAutomata.three_regime_crossover_1101
#check @CernyAutomata.szykula_crossover_724
#check @CernyAutomata.harmonicSum
#check @CernyAutomata.telWeight
#check @CernyAutomata.telSuffixSum
#check @CernyAutomata.sum_Ico_inv_mul_succ
#check @CernyAutomata.telWeight_mem_Icc
#check @CernyAutomata.telSuffixSum_exact
#check @CernyAutomata.two_t_one_add_M_le
#check @CernyAutomata.dualUpperBound
#check @CernyAutomata.dualUpperBoundEarly4
#check @CernyAutomata.SinkFreeCorankProfile
#check @CernyAutomata.SinkFreeCorankProfile.totalReset
#check @CernyAutomata.sum_range_triangular_rat
#check @CernyAutomata.sum_Icc_falling_tri_rat
#check @CernyAutomata.sum_Ico_frankl_tail
#check @CernyAutomata.corankProfile_telescoping_core
#check @CernyAutomata.corankProfile_le_dualUpperBound
#check @CernyAutomata.corankProfile_le_dualUpperBound_early4
#check @CernyAutomata.nine_eighths_pow_13_gt
#check @CernyAutomata.harmonicSum_geometric_bound
#check @CernyAutomata.harmonicSum_13block_bound
#check @CernyAutomata.harmonicSum_le_323_184
#check @CernyAutomata.no_large_gap_bound
#check @CernyAutomata.regimeA_bound
#check @CernyAutomata.regimeB_analytic_bound
#check @CernyAutomata.regimeC_analytic_bound
#check @CernyAutomata.binSearchTri
#check @CernyAutomata.unimodalR0
#check @CernyAutomata.unimodalRhoStar
#check @CernyAutomata.checkBridgePair
#check @CernyAutomata.checkBridgeN
#check @CernyAutomata.allGrid
#check @CernyAutomata.bridge_all_684_pass
#check @CernyAutomata.finite_bridge_159_to_842
#check @CernyAutomata.as24_theorem_1_2_sinkfree_ge_159
#check @CernyAutomata.rystsov_le_as24ClosedPoly
#check @CernyAutomata.as24_theorem_1_2_all_n
#check @CernyAutomata.sumRangeChunked
#check @CernyAutomata.harmonicScaledLo
#check @CernyAutomata.harmonicScaledHi
#check @CernyAutomata.harmonicSum_sandwich
#check @CernyAutomata.harmonic_200_484_bounds
#check @CernyAutomata.as24_refute_one_sixth_at_1000
#print axioms CernyAutomata.pinFrankl
#print axioms CernyAutomata.as24ClosedRat
#print axioms CernyAutomata.as24ClosedPoly
#print axioms CernyAutomata.threeRegimeClosedPoly
#print axioms CernyAutomata.szykulaPoly
#print axioms CernyAutomata.oneSixthPoly
#print axioms CernyAutomata.as24ClosedRat_eq_div
#print axioms CernyAutomata.floor_as24ClosedRat
#print axioms CernyAutomata.nat_le_as24ClosedPoly_of_rat_le
#print axioms CernyAutomata.six_dvd_cube_sub
#print axioms CernyAutomata.as24_crossover_158_159
#print axioms CernyAutomata.as24_small_ge_pinFrankl
#print axioms CernyAutomata.as24_lt_pinFrankl_ge_159
#print axioms CernyAutomata.three_regime_crossover_1101
#print axioms CernyAutomata.szykula_crossover_724
#print axioms CernyAutomata.harmonicSum
#print axioms CernyAutomata.telWeight
#print axioms CernyAutomata.telSuffixSum
#print axioms CernyAutomata.sum_Ico_inv_mul_succ
#print axioms CernyAutomata.telWeight_mem_Icc
#print axioms CernyAutomata.telSuffixSum_exact
#print axioms CernyAutomata.two_t_one_add_M_le
#print axioms CernyAutomata.dualUpperBound
#print axioms CernyAutomata.dualUpperBoundEarly4
#print axioms CernyAutomata.SinkFreeCorankProfile
#print axioms CernyAutomata.SinkFreeCorankProfile.totalReset
#print axioms CernyAutomata.sum_range_triangular_rat
#print axioms CernyAutomata.sum_Icc_falling_tri_rat
#print axioms CernyAutomata.sum_Ico_frankl_tail
#print axioms CernyAutomata.corankProfile_telescoping_core
#print axioms CernyAutomata.corankProfile_le_dualUpperBound
#print axioms CernyAutomata.corankProfile_le_dualUpperBound_early4
#print axioms CernyAutomata.nine_eighths_pow_13_gt
#print axioms CernyAutomata.harmonicSum_geometric_bound
#print axioms CernyAutomata.harmonicSum_13block_bound
#print axioms CernyAutomata.harmonicSum_le_323_184
#print axioms CernyAutomata.no_large_gap_bound
#print axioms CernyAutomata.regimeA_bound
#print axioms CernyAutomata.regimeB_analytic_bound
#print axioms CernyAutomata.regimeC_analytic_bound
#print axioms CernyAutomata.binSearchTri
#print axioms CernyAutomata.unimodalR0
#print axioms CernyAutomata.unimodalRhoStar
#print axioms CernyAutomata.checkBridgePair
#print axioms CernyAutomata.checkBridgeN
#print axioms CernyAutomata.allGrid
#print axioms CernyAutomata.bridge_all_684_pass
#print axioms CernyAutomata.finite_bridge_159_to_842
#print axioms CernyAutomata.as24_theorem_1_2_sinkfree_ge_159
#print axioms CernyAutomata.rystsov_le_as24ClosedPoly
#print axioms CernyAutomata.as24_theorem_1_2_all_n
#print axioms CernyAutomata.sumRangeChunked
#print axioms CernyAutomata.harmonicScaledLo
#print axioms CernyAutomata.harmonicScaledHi
#print axioms CernyAutomata.harmonicSum_sandwich
#print axioms CernyAutomata.harmonic_200_484_bounds
#print axioms CernyAutomata.as24_refute_one_sixth_at_1000

/-! ## Module `CernyAutomata.RREFAndPowerOfTwo` (39 declarations) -/
#check @CernyAutomata.charVec
#check @CernyAutomata.onesVec
#check @CernyAutomata.IsZeroOne
#check @CernyAutomata.charVec_isZeroOne
#check @CernyAutomata.onesVec_isZeroOne
#check @CernyAutomata.charVec_injective
#check @CernyAutomata.charVec_ne_zero_of_nonempty
#check @CernyAutomata.charVec_ne_onesVec_of_ne_univ
#check @CernyAutomata.onesVec_ne_zero
#check @CernyAutomata.charVec_compl
#check @CernyAutomata.sumFunctional
#check @CernyAutomata.zeroSumSubspace
#check @CernyAutomata.zeroAtSubspace
#check @CernyAutomata.coordEval
#check @CernyAutomata.restrictCoords
#check @CernyAutomata.finrank_inf_ker_add_one
#check @CernyAutomata.exists_pivot_coords
#check @CernyAutomata.zeroOneToBool
#check @CernyAutomata.zeroOneToBool_inj_on
#check @CernyAutomata.card_zeroOne_in_submodule_le
#check @CernyAutomata.card_nonzero_zeroOne_in_submodule_le
#check @CernyAutomata.cor2A_dim_norm0_ge
#check @CernyAutomata.cor2B_dim_zeroAt_ge
#check @CernyAutomata.pow2_distinct_sizes_sum
#check @CernyAutomata.pow2_complement_sum_parity_sharpening
#check @CernyAutomata.c5CollisionS1
#check @CernyAutomata.c5CollisionS2
#check @CernyAutomata.c5_forward_induction_collision
#check @CernyAutomata.sum_Ico_log2_add
#check @CernyAutomata.eulerianBound
#check @CernyAutomata.isPow2Ge4
#check @CernyAutomata.isPow2Ge4_iff
#check @CernyAutomata.eulerianBoundPow2
#check @CernyAutomata.avoidingBound
#check @CernyAutomata.eulerianBound_eq_sum
#check @CernyAutomata.avoidingBound_eq_sum
#check @CernyAutomata.eulerianBound_lt_kari
#check @CernyAutomata.avoidingBound_lt_szykula
#check @CernyAutomata.eulerianBoundPow2_values
#print axioms CernyAutomata.charVec
#print axioms CernyAutomata.onesVec
#print axioms CernyAutomata.IsZeroOne
#print axioms CernyAutomata.charVec_isZeroOne
#print axioms CernyAutomata.onesVec_isZeroOne
#print axioms CernyAutomata.charVec_injective
#print axioms CernyAutomata.charVec_ne_zero_of_nonempty
#print axioms CernyAutomata.charVec_ne_onesVec_of_ne_univ
#print axioms CernyAutomata.onesVec_ne_zero
#print axioms CernyAutomata.charVec_compl
#print axioms CernyAutomata.sumFunctional
#print axioms CernyAutomata.zeroSumSubspace
#print axioms CernyAutomata.zeroAtSubspace
#print axioms CernyAutomata.coordEval
#print axioms CernyAutomata.restrictCoords
#print axioms CernyAutomata.finrank_inf_ker_add_one
#print axioms CernyAutomata.exists_pivot_coords
#print axioms CernyAutomata.zeroOneToBool
#print axioms CernyAutomata.zeroOneToBool_inj_on
#print axioms CernyAutomata.card_zeroOne_in_submodule_le
#print axioms CernyAutomata.card_nonzero_zeroOne_in_submodule_le
#print axioms CernyAutomata.cor2A_dim_norm0_ge
#print axioms CernyAutomata.cor2B_dim_zeroAt_ge
#print axioms CernyAutomata.pow2_distinct_sizes_sum
#print axioms CernyAutomata.pow2_complement_sum_parity_sharpening
#print axioms CernyAutomata.c5CollisionS1
#print axioms CernyAutomata.c5CollisionS2
#print axioms CernyAutomata.c5_forward_induction_collision
#print axioms CernyAutomata.sum_Ico_log2_add
#print axioms CernyAutomata.eulerianBound
#print axioms CernyAutomata.isPow2Ge4
#print axioms CernyAutomata.isPow2Ge4_iff
#print axioms CernyAutomata.eulerianBoundPow2
#print axioms CernyAutomata.avoidingBound
#print axioms CernyAutomata.eulerianBound_eq_sum
#print axioms CernyAutomata.avoidingBound_eq_sum
#print axioms CernyAutomata.eulerianBound_lt_kari
#print axioms CernyAutomata.avoidingBound_lt_szykula
#print axioms CernyAutomata.eulerianBoundPow2_values

/-! ## Module `CernyAutomata.CernyWielandtLaws` (55 declarations) -/
#check @CernyAutomata.cmaxCerny
#check @CernyAutomata.cmaxWielandt
#check @CernyAutomata.cmaxCerny_eq_qr
#check @CernyAutomata.cmaxWielandt_eq_qr
#check @CernyAutomata.cmaxCerny_two
#check @CernyAutomata.cmaxCerny_sub_cmaxWielandt
#check @CernyAutomata.prefixSubset
#check @CernyAutomata.card_prefixSubset
#check @CernyAutomata.cerny_preimg_a_extends
#check @CernyAutomata.wielandt_preimg_a_extends
#check @CernyAutomata.cerny_ext_exact
#check @CernyAutomata.wielandt_ext_exact
#check @CernyAutomata.wielandt_linear_run
#check @CernyAutomata.wielandt_avoiding_exact
#check @CernyAutomata.frobeniusNotInSemigroup
#check @CernyAutomata.wielandt_walk_one_to_one
#check @CernyAutomata.wielandt_exact_rt
#check @CernyAutomata.pairDist
#check @CernyAutomata.unorderedPairDist
#check @CernyAutomata.unorderedPairDist_symm
#check @CernyAutomata.exists_pair_dist_le
#check @CernyAutomata.optCoord
#check @CernyAutomata.optCoord_lt
#check @CernyAutomata.optCoord_strictMono
#check @CernyAutomata.optUSet
#check @CernyAutomata.card_optUSet
#check @CernyAutomata.optUSet_pair_dist_ge
#check @CernyAutomata.uC
#check @CernyAutomata.uC_lt
#check @CernyAutomata.uC_injective
#check @CernyAutomata.uC_zero_iff
#check @CernyAutomata.uC_b
#check @CernyAutomata.uC_a
#check @CernyAutomata.cerny_pairDist_step
#check @CernyAutomata.cerny_pairDist_lipschitz
#check @CernyAutomata.cerny_pair_merge_lower
#check @CernyAutomata.cernyGapWord
#check @CernyAutomata.cernyGapWord_length
#check @CernyAutomata.cerny_gap_iter
#check @CernyAutomata.cerny_pair_merge_upper
#check @CernyAutomata.cerny_cmax_exact
#check @CernyAutomata.uW
#check @CernyAutomata.uW_lt
#check @CernyAutomata.uW_injective
#check @CernyAutomata.uW_b
#check @CernyAutomata.uW_a
#check @CernyAutomata.wielandt_pairDist_step
#check @CernyAutomata.wielandt_pairDist_lipschitz
#check @CernyAutomata.wielandt_pair_merge_lower
#check @CernyAutomata.wielandtGapWord
#check @CernyAutomata.wielandtGapWord_length
#check @CernyAutomata.wielandt_gap_iter
#check @CernyAutomata.wielandt_pair_merge_upper
#check @CernyAutomata.wielandt_cmax_exact
#check @CernyAutomata.cerny_rank_wall_barrier
#print axioms CernyAutomata.cmaxCerny
#print axioms CernyAutomata.cmaxWielandt
#print axioms CernyAutomata.cmaxCerny_eq_qr
#print axioms CernyAutomata.cmaxWielandt_eq_qr
#print axioms CernyAutomata.cmaxCerny_two
#print axioms CernyAutomata.cmaxCerny_sub_cmaxWielandt
#print axioms CernyAutomata.prefixSubset
#print axioms CernyAutomata.card_prefixSubset
#print axioms CernyAutomata.cerny_preimg_a_extends
#print axioms CernyAutomata.wielandt_preimg_a_extends
#print axioms CernyAutomata.cerny_ext_exact
#print axioms CernyAutomata.wielandt_ext_exact
#print axioms CernyAutomata.wielandt_linear_run
#print axioms CernyAutomata.wielandt_avoiding_exact
#print axioms CernyAutomata.frobeniusNotInSemigroup
#print axioms CernyAutomata.wielandt_walk_one_to_one
#print axioms CernyAutomata.wielandt_exact_rt
#print axioms CernyAutomata.pairDist
#print axioms CernyAutomata.unorderedPairDist
#print axioms CernyAutomata.unorderedPairDist_symm
#print axioms CernyAutomata.exists_pair_dist_le
#print axioms CernyAutomata.optCoord
#print axioms CernyAutomata.optCoord_lt
#print axioms CernyAutomata.optCoord_strictMono
#print axioms CernyAutomata.optUSet
#print axioms CernyAutomata.card_optUSet
#print axioms CernyAutomata.optUSet_pair_dist_ge
#print axioms CernyAutomata.uC
#print axioms CernyAutomata.uC_lt
#print axioms CernyAutomata.uC_injective
#print axioms CernyAutomata.uC_zero_iff
#print axioms CernyAutomata.uC_b
#print axioms CernyAutomata.uC_a
#print axioms CernyAutomata.cerny_pairDist_step
#print axioms CernyAutomata.cerny_pairDist_lipschitz
#print axioms CernyAutomata.cerny_pair_merge_lower
#print axioms CernyAutomata.cernyGapWord
#print axioms CernyAutomata.cernyGapWord_length
#print axioms CernyAutomata.cerny_gap_iter
#print axioms CernyAutomata.cerny_pair_merge_upper
#print axioms CernyAutomata.cerny_cmax_exact
#print axioms CernyAutomata.uW
#print axioms CernyAutomata.uW_lt
#print axioms CernyAutomata.uW_injective
#print axioms CernyAutomata.uW_b
#print axioms CernyAutomata.uW_a
#print axioms CernyAutomata.wielandt_pairDist_step
#print axioms CernyAutomata.wielandt_pairDist_lipschitz
#print axioms CernyAutomata.wielandt_pair_merge_lower
#print axioms CernyAutomata.wielandtGapWord
#print axioms CernyAutomata.wielandtGapWord_length
#print axioms CernyAutomata.wielandt_gap_iter
#print axioms CernyAutomata.wielandt_pair_merge_upper
#print axioms CernyAutomata.wielandt_cmax_exact
#print axioms CernyAutomata.cerny_rank_wall_barrier

/-! ## Module `CernyAutomata.ExtremalWitnesses` (46 declarations) -/
#check @CernyAutomata.maskToFinset
#check @CernyAutomata.fullMask
#check @CernyAutomata.stepMask
#check @CernyAutomata.evalMask
#check @CernyAutomata.testBit_foldl_or
#check @CernyAutomata.maskToFinset_fullMask
#check @CernyAutomata.maskToFinset_stepMask
#check @CernyAutomata.stepMask_lt_two_pow
#check @CernyAutomata.evalMask_lt_two_pow
#check @CernyAutomata.maskToFinset_evalMask
#check @CernyAutomata.eq_one_shiftLeft_of_maskToFinset_singleton
#check @CernyAutomata.allRangeChunked
#check @CernyAutomata.allRangeChunked_sound
#check @CernyAutomata.checkDistCert
#check @CernyAutomata.evalMask_dist_le
#check @CernyAutomata.sync_lower_of_distCert
#check @CernyAutomata.avoid_lower_of_distCert
#check @CernyAutomata.isSyncWord_of_evalMask
#check @CernyAutomata.isAvoidWord_of_evalMask
#check @CernyAutomata.eul4Witness1
#check @CernyAutomata.eul4Witness2
#check @CernyAutomata.eul4Dist1
#check @CernyAutomata.eul4Dist2
#check @CernyAutomata.eul4Witness1_isEulerian
#check @CernyAutomata.eul4Witness1_exact_rt
#check @CernyAutomata.eul4Witness2_isEulerian
#check @CernyAutomata.eul4Witness2_exact_rt
#check @CernyAutomata.tern3AvoidWitness
#check @CernyAutomata.tern3Dist
#check @CernyAutomata.tern3AvoidWitness_exact_at_and_rt
#check @CernyAutomata.eul6Witness
#check @CernyAutomata.eul6SyncWord
#check @CernyAutomata.eul6Dist
#check @CernyAutomata.eul6Witness_isEulerian
#check @CernyAutomata.eul6Witness_exact_rt
#check @CernyAutomata.martyugin7Witness
#check @CernyAutomata.martyugin7SyncWord
#check @CernyAutomata.martyugin7Dist
#check @CernyAutomata.martyugin7Witness_isEulerian
#check @CernyAutomata.martyugin7Witness_exact_rt
#check @CernyAutomata.sink5Witness
#check @CernyAutomata.sink5Dist
#check @CernyAutomata.sink6Witness
#check @CernyAutomata.sink6Dist
#check @CernyAutomata.sink5Witness_sink_and_exact_rt
#check @CernyAutomata.sink6Witness_sink_and_exact_rt
#print axioms CernyAutomata.maskToFinset
#print axioms CernyAutomata.fullMask
#print axioms CernyAutomata.stepMask
#print axioms CernyAutomata.evalMask
#print axioms CernyAutomata.testBit_foldl_or
#print axioms CernyAutomata.maskToFinset_fullMask
#print axioms CernyAutomata.maskToFinset_stepMask
#print axioms CernyAutomata.stepMask_lt_two_pow
#print axioms CernyAutomata.evalMask_lt_two_pow
#print axioms CernyAutomata.maskToFinset_evalMask
#print axioms CernyAutomata.eq_one_shiftLeft_of_maskToFinset_singleton
#print axioms CernyAutomata.allRangeChunked
#print axioms CernyAutomata.allRangeChunked_sound
#print axioms CernyAutomata.checkDistCert
#print axioms CernyAutomata.evalMask_dist_le
#print axioms CernyAutomata.sync_lower_of_distCert
#print axioms CernyAutomata.avoid_lower_of_distCert
#print axioms CernyAutomata.isSyncWord_of_evalMask
#print axioms CernyAutomata.isAvoidWord_of_evalMask
#print axioms CernyAutomata.eul4Witness1
#print axioms CernyAutomata.eul4Witness2
#print axioms CernyAutomata.eul4Dist1
#print axioms CernyAutomata.eul4Dist2
#print axioms CernyAutomata.eul4Witness1_isEulerian
#print axioms CernyAutomata.eul4Witness1_exact_rt
#print axioms CernyAutomata.eul4Witness2_isEulerian
#print axioms CernyAutomata.eul4Witness2_exact_rt
#print axioms CernyAutomata.tern3AvoidWitness
#print axioms CernyAutomata.tern3Dist
#print axioms CernyAutomata.tern3AvoidWitness_exact_at_and_rt
#print axioms CernyAutomata.eul6Witness
#print axioms CernyAutomata.eul6SyncWord
#print axioms CernyAutomata.eul6Dist
#print axioms CernyAutomata.eul6Witness_isEulerian
#print axioms CernyAutomata.eul6Witness_exact_rt
#print axioms CernyAutomata.martyugin7Witness
#print axioms CernyAutomata.martyugin7SyncWord
#print axioms CernyAutomata.martyugin7Dist
#print axioms CernyAutomata.martyugin7Witness_isEulerian
#print axioms CernyAutomata.martyugin7Witness_exact_rt
#print axioms CernyAutomata.sink5Witness
#print axioms CernyAutomata.sink5Dist
#print axioms CernyAutomata.sink6Witness
#print axioms CernyAutomata.sink6Dist
#print axioms CernyAutomata.sink5Witness_sink_and_exact_rt
#print axioms CernyAutomata.sink6Witness_sink_and_exact_rt

/-! ## Module `CernyAutomata.AutomatonBounds` (7 declarations) -/
#check @CernyAutomata.IsPseudoEulerian
#check @CernyAutomata.IsStronglyConnected
#check @CernyAutomata.HasAvoidingThresholdAtMost
#check @CernyAutomata.isPseudoEulerian_of_isEulerian
#check @CernyAutomata.pseudo_eulerian_reset_threshold_le
#check @CernyAutomata.eulerian_reset_threshold_le
#check @CernyAutomata.strongly_connected_avoiding_threshold_le
#print axioms CernyAutomata.IsPseudoEulerian
#print axioms CernyAutomata.IsStronglyConnected
#print axioms CernyAutomata.HasAvoidingThresholdAtMost
#print axioms CernyAutomata.isPseudoEulerian_of_isEulerian
#print axioms CernyAutomata.pseudo_eulerian_reset_threshold_le
#print axioms CernyAutomata.eulerian_reset_threshold_le
#print axioms CernyAutomata.strongly_connected_avoiding_threshold_le

/-! ## Module `CernyAutomata.KariCorank` (12 declarations) -/
#check @CernyAutomata.kari6DFA
#check @CernyAutomata.maskCard
#check @CernyAutomata.maskCard_eq_sum_range
#check @CernyAutomata.maskCard_eq_card_maskToFinset
#check @CernyAutomata.card_imgSet_le_of_evalMask
#check @CernyAutomata.rank_lower_of_distCert
#check @CernyAutomata.kari6Corank4Word
#check @CernyAutomata.kari6SyncWord
#check @CernyAutomata.kari6Dist
#check @CernyAutomata.kari6_corank4_threshold_eq_17
#check @CernyAutomata.kari6_exact_rt
#check @CernyAutomata.kari6_corank_profile
#print axioms CernyAutomata.kari6DFA
#print axioms CernyAutomata.maskCard
#print axioms CernyAutomata.maskCard_eq_sum_range
#print axioms CernyAutomata.maskCard_eq_card_maskToFinset
#print axioms CernyAutomata.card_imgSet_le_of_evalMask
#print axioms CernyAutomata.rank_lower_of_distCert
#print axioms CernyAutomata.kari6Corank4Word
#print axioms CernyAutomata.kari6SyncWord
#print axioms CernyAutomata.kari6Dist
#print axioms CernyAutomata.kari6_corank4_threshold_eq_17
#print axioms CernyAutomata.kari6_exact_rt
#print axioms CernyAutomata.kari6_corank_profile

/-! ## Module `CernyAutomata.Sink5Bound` (5 declarations) -/
#check @CernyAutomata.binary_sink2_max_reset_threshold_eq_1
#check @CernyAutomata.binary_sink3_max_reset_threshold_eq_3
#check @CernyAutomata.binary_sink4_max_reset_threshold_eq_6
#check @CernyAutomata.binary_sink5_reset_threshold_le_9
#check @CernyAutomata.binary_sink5_max_reset_threshold_eq_9
#print axioms CernyAutomata.binary_sink2_max_reset_threshold_eq_1
#print axioms CernyAutomata.binary_sink3_max_reset_threshold_eq_3
#print axioms CernyAutomata.binary_sink4_max_reset_threshold_eq_6
#print axioms CernyAutomata.binary_sink5_reset_threshold_le_9
#print axioms CernyAutomata.binary_sink5_max_reset_threshold_eq_9

/-! ## Module `CernyAutomata.SinkFreeDFABridge` (7 declarations) -/
#check @CernyAutomata.IsSinkFree
#check @CernyAutomata.FranklSubsetCompBound
#check @CernyAutomata.PinRank3Bound
#check @CernyAutomata.szykula_lemma2
#check @CernyAutomata.pin_frankl_dfa_bound
#check @CernyAutomata.as24_sinkfree_dfa_bound_ge_159
#check @CernyAutomata.as24_dfa_bound_all_n
#print axioms CernyAutomata.IsSinkFree
#print axioms CernyAutomata.FranklSubsetCompBound
#print axioms CernyAutomata.PinRank3Bound
#print axioms CernyAutomata.szykula_lemma2
#print axioms CernyAutomata.pin_frankl_dfa_bound
#print axioms CernyAutomata.as24_sinkfree_dfa_bound_ge_159
#print axioms CernyAutomata.as24_dfa_bound_all_n

/-! ## Module `CernyAutomata.FranklBound` (3 declarations) -/
#check @CernyAutomata.frankl_subset_comp_bound
#check @CernyAutomata.as24_sinkfree_dfa_bound_ge_159_unconditional
#check @CernyAutomata.as24_dfa_bound_all_n_unconditional
#print axioms CernyAutomata.frankl_subset_comp_bound
#print axioms CernyAutomata.as24_sinkfree_dfa_bound_ge_159_unconditional
#print axioms CernyAutomata.as24_dfa_bound_all_n_unconditional

/-! ## Module `CernyAutomata.PinRank3` (2 declarations) -/
#check @CernyAutomata.pin_rank3_bound
#check @CernyAutomata.pin_frankl_dfa_bound_unconditional
#print axioms CernyAutomata.pin_rank3_bound
#print axioms CernyAutomata.pin_frankl_dfa_bound_unconditional

/-! ## Module `CernyAutomata.SmallProfiles` (17 declarations) -/
#check @CernyAutomata.HasExactCompThreshold
#check @CernyAutomata.HasExactExtThreshold
#check @CernyAutomata.b3DFA
#check @CernyAutomata.t31DFA
#check @CernyAutomata.t32DFA
#check @CernyAutomata.cpr4DFA
#check @CernyAutomata.t41DFA
#check @CernyAutomata.t42DFA
#check @CernyAutomata.roman5DFA
#check @CernyAutomata.b3_full_profile
#check @CernyAutomata.t31_full_profile
#check @CernyAutomata.t32_full_profile
#check @CernyAutomata.cpr4_full_profile
#check @CernyAutomata.t41_full_profile
#check @CernyAutomata.t42_full_profile
#check @CernyAutomata.roman5_full_profile
#check @CernyAutomata.kari6_comp_ext_avoid_profile
#print axioms CernyAutomata.HasExactCompThreshold
#print axioms CernyAutomata.HasExactExtThreshold
#print axioms CernyAutomata.b3DFA
#print axioms CernyAutomata.t31DFA
#print axioms CernyAutomata.t32DFA
#print axioms CernyAutomata.cpr4DFA
#print axioms CernyAutomata.t41DFA
#print axioms CernyAutomata.t42DFA
#print axioms CernyAutomata.roman5DFA
#print axioms CernyAutomata.b3_full_profile
#print axioms CernyAutomata.t31_full_profile
#print axioms CernyAutomata.t32_full_profile
#print axioms CernyAutomata.cpr4_full_profile
#print axioms CernyAutomata.t41_full_profile
#print axioms CernyAutomata.t42_full_profile
#print axioms CernyAutomata.roman5_full_profile
#print axioms CernyAutomata.kari6_comp_ext_avoid_profile
