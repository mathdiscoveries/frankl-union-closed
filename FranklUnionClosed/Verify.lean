/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import FranklUnionClosed

/-!
# Pure-Kernel Audit (`FranklUnionClosed.Verify`)

Audits 100% of public declarations across `FranklUnionClosed.Basic`,
`FranklUnionClosed.PicardAndSteiner`, `FranklUnionClosed.MinimaxAndCodim2`, and
`FranklUnionClosed.CrossFiberSeesaw` via `#check @...` and `#print axioms ...`.

Generated and checked by AI systems.
-/

/-! ## Basic.lean (156 public declarations) -/
#check @FranklUnionClosed.IsUnionClosed
#print axioms FranklUnionClosed.IsUnionClosed
#check @FranklUnionClosed.elementFreq
#print axioms FranklUnionClosed.elementFreq
#check @FranklUnionClosed.familyUniverse
#print axioms FranklUnionClosed.familyUniverse
#check @FranklUnionClosed.SatisfiesFrankl
#print axioms FranklUnionClosed.SatisfiesFrankl
#check @FranklUnionClosed.SatisfiesFranklOn
#print axioms FranklUnionClosed.SatisfiesFranklOn
#check @FranklUnionClosed.mem_familyUniverse_iff
#print axioms FranklUnionClosed.mem_familyUniverse_iff
#check @FranklUnionClosed.card_filter_add_card_filter_not
#print axioms FranklUnionClosed.card_filter_add_card_filter_not
#check @FranklUnionClosed.isUnionClosed_insert_empty
#print axioms FranklUnionClosed.isUnionClosed_insert_empty
#check @FranklUnionClosed.elementFreq_insert_empty
#print axioms FranklUnionClosed.elementFreq_insert_empty
#check @FranklUnionClosed.familyUniverse_insert_empty
#print axioms FranklUnionClosed.familyUniverse_insert_empty
#check @FranklUnionClosed.frankl_empty_normalization_iff
#print axioms FranklUnionClosed.frankl_empty_normalization_iff
#check @FranklUnionClosed.frankl_three_formulations_equiv
#print axioms FranklUnionClosed.frankl_three_formulations_equiv
#check @FranklUnionClosed.elementFreq_le_card
#print axioms FranklUnionClosed.elementFreq_le_card
#check @FranklUnionClosed.sum_elementFreq_eq_sum_card
#print axioms FranklUnionClosed.sum_elementFreq_eq_sum_card
#check @FranklUnionClosed.biUnion_subset_mem_of_isUnionClosed
#print axioms FranklUnionClosed.biUnion_subset_mem_of_isUnionClosed
#check @FranklUnionClosed.biUnion_mem_of_isUnionClosed
#print axioms FranklUnionClosed.biUnion_mem_of_isUnionClosed
#check @FranklUnionClosed.univ_mem_of_isUnionClosed_spanning
#print axioms FranklUnionClosed.univ_mem_of_isUnionClosed_spanning
#check @FranklUnionClosed.baseMin
#print axioms FranklUnionClosed.baseMin
#check @FranklUnionClosed.IsMod
#print axioms FranklUnionClosed.IsMod
#check @FranklUnionClosed.IsUCM
#print axioms FranklUnionClosed.IsUCM
#check @FranklUnionClosed.IsUCMPlus
#print axioms FranklUnionClosed.IsUCMPlus
#check @FranklUnionClosed.IsEqMod
#print axioms FranklUnionClosed.IsEqMod
#check @FranklUnionClosed.IsEqMod.toUCM
#print axioms FranklUnionClosed.IsEqMod.toUCM
#check @FranklUnionClosed.IsUCM.toMod
#print axioms FranklUnionClosed.IsUCM.toMod
#check @FranklUnionClosed.IsUCMPlus.toUCM
#print axioms FranklUnionClosed.IsUCMPlus.toUCM
#check @FranklUnionClosed.IsMod.anti
#print axioms FranklUnionClosed.IsMod.anti
#check @FranklUnionClosed.IsUCM.anti
#print axioms FranklUnionClosed.IsUCM.anti
#check @FranklUnionClosed.IsUCMPlus.anti
#print axioms FranklUnionClosed.IsUCMPlus.anti
#check @FranklUnionClosed.univ_mem_of_isMod_univ
#print axioms FranklUnionClosed.univ_mem_of_isMod_univ
#check @FranklUnionClosed.baseMin_subset_of_spanning
#print axioms FranklUnionClosed.baseMin_subset_of_spanning
#check @FranklUnionClosed.isMod_baseMin_iff
#print axioms FranklUnionClosed.isMod_baseMin_iff
#check @FranklUnionClosed.isUCM_baseMin_iff
#print axioms FranklUnionClosed.isUCM_baseMin_iff
#check @FranklUnionClosed.isUCMPlus_baseMin_iff
#print axioms FranklUnionClosed.isUCMPlus_baseMin_iff
#check @FranklUnionClosed.isUCM_univ
#print axioms FranklUnionClosed.isUCM_univ
#check @FranklUnionClosed.isMod_univ
#print axioms FranklUnionClosed.isMod_univ
#check @FranklUnionClosed.IsWeightSimplex
#print axioms FranklUnionClosed.IsWeightSimplex
#check @FranklUnionClosed.uniformWeight
#print axioms FranklUnionClosed.uniformWeight
#check @FranklUnionClosed.isWeightSimplex_uniformWeight
#print axioms FranklUnionClosed.isWeightSimplex_uniformWeight
#check @FranklUnionClosed.setWeight
#print axioms FranklUnionClosed.setWeight
#check @FranklUnionClosed.weightedFreqSum
#print axioms FranklUnionClosed.weightedFreqSum
#check @FranklUnionClosed.weightedFreqSum_eq_sum_setWeight
#print axioms FranklUnionClosed.weightedFreqSum_eq_sum_setWeight
#check @FranklUnionClosed.weightedFreqSum_uniformWeight
#print axioms FranklUnionClosed.weightedFreqSum_uniformWeight
#check @FranklUnionClosed.setWeight_uniformWeight
#print axioms FranklUnionClosed.setWeight_uniformWeight
#check @FranklUnionClosed.exists_freq_ge_of_weightedFreqSum_ge
#print axioms FranklUnionClosed.exists_freq_ge_of_weightedFreqSum_ge
#check @FranklUnionClosed.weightedAvg_ge_half_implies_frankl
#print axioms FranklUnionClosed.weightedAvg_ge_half_implies_frankl
#check @FranklUnionClosed.elementFreq_univ
#print axioms FranklUnionClosed.elementFreq_univ
#check @FranklUnionClosed.two_mul_elementFreq_univ
#print axioms FranklUnionClosed.two_mul_elementFreq_univ
#check @FranklUnionClosed.weightedFreqSum_powerset_univ
#print axioms FranklUnionClosed.weightedFreqSum_powerset_univ
#check @FranklUnionClosed.ModLowerBound
#print axioms FranklUnionClosed.ModLowerBound
#check @FranklUnionClosed.ModUpperBound
#print axioms FranklUnionClosed.ModUpperBound
#check @FranklUnionClosed.HasExactModValue
#print axioms FranklUnionClosed.HasExactModValue
#check @FranklUnionClosed.UCMLowerBound
#print axioms FranklUnionClosed.UCMLowerBound
#check @FranklUnionClosed.UCMUpperBound
#print axioms FranklUnionClosed.UCMUpperBound
#check @FranklUnionClosed.HasExactUCMValue
#print axioms FranklUnionClosed.HasExactUCMValue
#check @FranklUnionClosed.UCMPlusLowerBound
#print axioms FranklUnionClosed.UCMPlusLowerBound
#check @FranklUnionClosed.UCMPlusUpperBound
#print axioms FranklUnionClosed.UCMPlusUpperBound
#check @FranklUnionClosed.HasExactUCMPlusValue
#print axioms FranklUnionClosed.HasExactUCMPlusValue
#check @FranklUnionClosed.ModLowerBound.toUCM
#print axioms FranklUnionClosed.ModLowerBound.toUCM
#check @FranklUnionClosed.UCMLowerBound.toUCMPlus
#print axioms FranklUnionClosed.UCMLowerBound.toUCMPlus
#check @FranklUnionClosed.UCMUpperBound.toMod
#print axioms FranklUnionClosed.UCMUpperBound.toMod
#check @FranklUnionClosed.UCMPlusUpperBound.toUCM
#print axioms FranklUnionClosed.UCMPlusUpperBound.toUCM
#check @FranklUnionClosed.ModLowerBound.mono
#print axioms FranklUnionClosed.ModLowerBound.mono
#check @FranklUnionClosed.UCMLowerBound.mono
#print axioms FranklUnionClosed.UCMLowerBound.mono
#check @FranklUnionClosed.UCMPlusLowerBound.mono
#print axioms FranklUnionClosed.UCMPlusLowerBound.mono
#check @FranklUnionClosed.ucmUpperBound_half
#print axioms FranklUnionClosed.ucmUpperBound_half
#check @FranklUnionClosed.modUpperBound_half
#print axioms FranklUnionClosed.modUpperBound_half
#check @FranklUnionClosed.modLowerBound_le_upperBound
#print axioms FranklUnionClosed.modLowerBound_le_upperBound
#check @FranklUnionClosed.ucmLowerBound_le_upperBound
#print axioms FranklUnionClosed.ucmLowerBound_le_upperBound
#check @FranklUnionClosed.ucmPlusLowerBound_le_upperBound
#print axioms FranklUnionClosed.ucmPlusLowerBound_le_upperBound
#check @FranklUnionClosed.HasExactModValue.unique
#print axioms FranklUnionClosed.HasExactModValue.unique
#check @FranklUnionClosed.HasExactUCMValue.unique
#print axioms FranklUnionClosed.HasExactUCMValue.unique
#check @FranklUnionClosed.HasExactUCMPlusValue.unique
#print axioms FranklUnionClosed.HasExactUCMPlusValue.unique
#check @FranklUnionClosed.not_modLowerBound_of_upperBound_lt
#print axioms FranklUnionClosed.not_modLowerBound_of_upperBound_lt
#check @FranklUnionClosed.exists_ratio_le_of_farkas
#print axioms FranklUnionClosed.exists_ratio_le_of_farkas
#check @FranklUnionClosed.modUpperBound_of_farkas
#print axioms FranklUnionClosed.modUpperBound_of_farkas
#check @FranklUnionClosed.ucmUpperBound_of_farkas
#print axioms FranklUnionClosed.ucmUpperBound_of_farkas
#check @FranklUnionClosed.ucmPlusUpperBound_of_farkas
#print axioms FranklUnionClosed.ucmPlusUpperBound_of_farkas
#check @FranklUnionClosed.embedLeft
#print axioms FranklUnionClosed.embedLeft
#check @FranklUnionClosed.leftPart
#print axioms FranklUnionClosed.leftPart
#check @FranklUnionClosed.rightPart
#print axioms FranklUnionClosed.rightPart
#check @FranklUnionClosed.mem_embedLeft_inl
#print axioms FranklUnionClosed.mem_embedLeft_inl
#check @FranklUnionClosed.not_mem_embedLeft_inr
#print axioms FranklUnionClosed.not_mem_embedLeft_inr
#check @FranklUnionClosed.embedLeft_empty
#print axioms FranklUnionClosed.embedLeft_empty
#check @FranklUnionClosed.embedLeft_union
#print axioms FranklUnionClosed.embedLeft_union
#check @FranklUnionClosed.mem_leftPart
#print axioms FranklUnionClosed.mem_leftPart
#check @FranklUnionClosed.mem_rightPart
#print axioms FranklUnionClosed.mem_rightPart
#check @FranklUnionClosed.leftPart_disjSum
#print axioms FranklUnionClosed.leftPart_disjSum
#check @FranklUnionClosed.rightPart_disjSum
#print axioms FranklUnionClosed.rightPart_disjSum
#check @FranklUnionClosed.disjSum_leftPart_rightPart
#print axioms FranklUnionClosed.disjSum_leftPart_rightPart
#check @FranklUnionClosed.disjSum_union_disjSum
#print axioms FranklUnionClosed.disjSum_union_disjSum
#check @FranklUnionClosed.disjSum_empty_eq_embedLeft
#print axioms FranklUnionClosed.disjSum_empty_eq_embedLeft
#check @FranklUnionClosed.leftPart_union
#print axioms FranklUnionClosed.leftPart_union
#check @FranklUnionClosed.rightPart_union
#print axioms FranklUnionClosed.rightPart_union
#check @FranklUnionClosed.traceFamily
#print axioms FranklUnionClosed.traceFamily
#check @FranklUnionClosed.fiber
#print axioms FranklUnionClosed.fiber
#check @FranklUnionClosed.mem_fiber_iff
#print axioms FranklUnionClosed.mem_fiber_iff
#check @FranklUnionClosed.fiber_card_eq_filter_card
#print axioms FranklUnionClosed.fiber_card_eq_filter_card
#check @FranklUnionClosed.card_eq_sum_fiber_card
#print axioms FranklUnionClosed.card_eq_sum_fiber_card
#check @FranklUnionClosed.elementFreq_inl_eq_sum_fiber
#print axioms FranklUnionClosed.elementFreq_inl_eq_sum_fiber
#check @FranklUnionClosed.elementFreq_inr_eq_sum_fiber
#print axioms FranklUnionClosed.elementFreq_inr_eq_sum_fiber
#check @FranklUnionClosed.IsFCExtension
#print axioms FranklUnionClosed.IsFCExtension
#check @FranklUnionClosed.IsFC
#print axioms FranklUnionClosed.IsFC
#check @FranklUnionClosed.fiber_isUCM_of_isFCExtension
#print axioms FranklUnionClosed.fiber_isUCM_of_isFCExtension
#check @FranklUnionClosed.isFC_of_ucmLowerBound_half
#print axioms FranklUnionClosed.isFC_of_ucmLowerBound_half
#check @FranklUnionClosed.isFC_of_modLowerBound_half
#print axioms FranklUnionClosed.isFC_of_modLowerBound_half
#check @FranklUnionClosed.isFC_mono
#print axioms FranklUnionClosed.isFC_mono
#check @FranklUnionClosed.isFC_insert_empty_iff
#print axioms FranklUnionClosed.isFC_insert_empty_iff
#check @FranklUnionClosed.not_isFC_of_farkas_ucm_list
#print axioms FranklUnionClosed.not_isFC_of_farkas_ucm_list
#check @FranklUnionClosed.not_isFC_of_farkas_ucm
#print axioms FranklUnionClosed.not_isFC_of_farkas_ucm
#check @FranklUnionClosed.permSet
#print axioms FranklUnionClosed.permSet
#check @FranklUnionClosed.permFamily
#print axioms FranklUnionClosed.permFamily
#check @FranklUnionClosed.permSet_inj
#print axioms FranklUnionClosed.permSet_inj
#check @FranklUnionClosed.permSet_union
#print axioms FranklUnionClosed.permSet_union
#check @FranklUnionClosed.permSet_card
#print axioms FranklUnionClosed.permSet_card
#check @FranklUnionClosed.permFamily_card
#print axioms FranklUnionClosed.permFamily_card
#check @FranklUnionClosed.mem_permFamily_iff
#print axioms FranklUnionClosed.mem_permFamily_iff
#check @FranklUnionClosed.elementFreq_permFamily
#print axioms FranklUnionClosed.elementFreq_permFamily
#check @FranklUnionClosed.isFC_permFamily_iff
#print axioms FranklUnionClosed.isFC_permFamily_iff
#check @FranklUnionClosed.sum_excess_nonneg_of_picardFlow
#print axioms FranklUnionClosed.sum_excess_nonneg_of_picardFlow
#check @FranklUnionClosed.modLowerBound_of_picardFlow
#print axioms FranklUnionClosed.modLowerBound_of_picardFlow
#check @FranklUnionClosed.finsetOfMask
#print axioms FranklUnionClosed.finsetOfMask
#check @FranklUnionClosed.maskOfFinset
#print axioms FranklUnionClosed.maskOfFinset
#check @FranklUnionClosed.mem_finsetOfMask
#print axioms FranklUnionClosed.mem_finsetOfMask
#check @FranklUnionClosed.maskOfFinset_lt
#print axioms FranklUnionClosed.maskOfFinset_lt
#check @FranklUnionClosed.testBit_maskOfFinset
#print axioms FranklUnionClosed.testBit_maskOfFinset
#check @FranklUnionClosed.finsetOfMask_maskOfFinset
#print axioms FranklUnionClosed.finsetOfMask_maskOfFinset
#check @FranklUnionClosed.maskOfFinset_finsetOfMask
#print axioms FranklUnionClosed.maskOfFinset_finsetOfMask
#check @FranklUnionClosed.maskOfFinset_inj
#print axioms FranklUnionClosed.maskOfFinset_inj
#check @FranklUnionClosed.maskOfFinset_union
#print axioms FranklUnionClosed.maskOfFinset_union
#check @FranklUnionClosed.or_lt_two_pow
#print axioms FranklUnionClosed.or_lt_two_pow
#check @FranklUnionClosed.BTree
#print axioms FranklUnionClosed.BTree
#check @FranklUnionClosed.BTree.get
#print axioms FranklUnionClosed.BTree.get
#check @FranklUnionClosed.BTree.addAt
#print axioms FranklUnionClosed.BTree.addAt
#check @FranklUnionClosed.BTree.mergeAdd
#print axioms FranklUnionClosed.BTree.mergeAdd
#check @FranklUnionClosed.BTree.ofFn
#print axioms FranklUnionClosed.BTree.ofFn
#check @FranklUnionClosed.BTree.allNonneg
#print axioms FranklUnionClosed.BTree.allNonneg
#check @FranklUnionClosed.BTree.get_ofFn
#print axioms FranklUnionClosed.BTree.get_ofFn
#check @FranklUnionClosed.BTree.get_addAt
#print axioms FranklUnionClosed.BTree.get_addAt
#check @FranklUnionClosed.BTree.get_mergeAdd
#print axioms FranklUnionClosed.BTree.get_mergeAdd
#check @FranklUnionClosed.BTree.allNonneg_eq_true_iff
#print axioms FranklUnionClosed.BTree.allNonneg_eq_true_iff
#check @FranklUnionClosed.applySparseArcs
#print axioms FranklUnionClosed.applySparseArcs
#check @FranklUnionClosed.verifySparsePicardFlow
#print axioms FranklUnionClosed.verifySparsePicardFlow
#check @FranklUnionClosed.sum_applySparseArcs_le
#print axioms FranklUnionClosed.sum_applySparseArcs_le
#check @FranklUnionClosed.sum_eInt_nonneg_of_verifySparsePicardFlow
#print axioms FranklUnionClosed.sum_eInt_nonneg_of_verifySparsePicardFlow
#check @FranklUnionClosed.ArcTree
#print axioms FranklUnionClosed.ArcTree
#check @FranklUnionClosed.ArcTree.allLt
#print axioms FranklUnionClosed.ArcTree.allLt
#check @FranklUnionClosed.ArcTree.eval
#print axioms FranklUnionClosed.ArcTree.eval
#check @FranklUnionClosed.verifyArcTreePicardFlow
#print axioms FranklUnionClosed.verifyArcTreePicardFlow
#check @FranklUnionClosed.sum_eInt_nonneg_of_verifyArcTreePicardFlow
#print axioms FranklUnionClosed.sum_eInt_nonneg_of_verifyArcTreePicardFlow
#check @FranklUnionClosed.BTree.sum
#print axioms FranklUnionClosed.BTree.sum
#check @FranklUnionClosed.BTree.sum_ofFn_range
#print axioms FranklUnionClosed.BTree.sum_ofFn_range
#check @FranklUnionClosed.BTree.sum_ofFn_finset
#print axioms FranklUnionClosed.BTree.sum_ofFn_finset
#check @FranklUnionClosed.isFC_iff_of_generated
#print axioms FranklUnionClosed.isFC_iff_of_generated
#check @FranklUnionClosed.natPopcount
#print axioms FranklUnionClosed.natPopcount
#check @FranklUnionClosed.natPopcount_eq_card_finsetOfMask
#print axioms FranklUnionClosed.natPopcount_eq_card_finsetOfMask
#check @FranklUnionClosed.natPopcount_maskOfFinset
#print axioms FranklUnionClosed.natPopcount_maskOfFinset

/-! ## PicardAndSteiner.lean (113 public declarations) -/
#check @FranklUnionClosed.upperLayer
#print axioms FranklUnionClosed.upperLayer
#check @FranklUnionClosed.empty_mem_upperLayer
#print axioms FranklUnionClosed.empty_mem_upperLayer
#check @FranklUnionClosed.mem_upperLayer_iff
#print axioms FranklUnionClosed.mem_upperLayer_iff
#check @FranklUnionClosed.upperLayer_isUnionClosed
#print axioms FranklUnionClosed.upperLayer_isUnionClosed
#check @FranklUnionClosed.upperLayerFlow
#print axioms FranklUnionClosed.upperLayerFlow
#check @FranklUnionClosed.upperLayer_uniform_modLowerBound_half
#print axioms FranklUnionClosed.upperLayer_uniform_modLowerBound_half
#check @FranklUnionClosed.upperLayer_modLowerBound_half
#print axioms FranklUnionClosed.upperLayer_modLowerBound_half
#check @FranklUnionClosed.upperLayer_isFC
#print axioms FranklUnionClosed.upperLayer_isFC
#check @FranklUnionClosed.upperLayerCut
#print axioms FranklUnionClosed.upperLayerCut
#check @FranklUnionClosed.upperLayerCut_isMod
#print axioms FranklUnionClosed.upperLayerCut_isMod
#check @FranklUnionClosed.upperLayerCut_freq_symm
#print axioms FranklUnionClosed.upperLayerCut_freq_symm
#check @FranklUnionClosed.upperLayer_not_modLowerBound_half
#print axioms FranklUnionClosed.upperLayer_not_modLowerBound_half
#check @FranklUnionClosed.upperLayer_picard_dichotomy
#print axioms FranklUnionClosed.upperLayer_picard_dichotomy
#check @FranklUnionClosed.picard_fc_of_contains_middle_layer
#print axioms FranklUnionClosed.picard_fc_of_contains_middle_layer
#check @FranklUnionClosed.star3
#print axioms FranklUnionClosed.star3
#check @FranklUnionClosed.star3Closure
#print axioms FranklUnionClosed.star3Closure
#check @FranklUnionClosed.star3_card
#print axioms FranklUnionClosed.star3_card
#check @FranklUnionClosed.star3_subset_star3Closure
#print axioms FranklUnionClosed.star3_subset_star3Closure
#check @FranklUnionClosed.star3Closure_isUnionClosed
#print axioms FranklUnionClosed.star3Closure_isUnionClosed
#check @FranklUnionClosed.star3Closure_generated
#print axioms FranklUnionClosed.star3Closure_generated
#check @FranklUnionClosed.star3Num
#print axioms FranklUnionClosed.star3Num
#check @FranklUnionClosed.star3Denom
#print axioms FranklUnionClosed.star3Denom
#check @FranklUnionClosed.cStar
#print axioms FranklUnionClosed.cStar
#check @FranklUnionClosed.two_pow_gt_sq_sub
#print axioms FranklUnionClosed.two_pow_gt_sq_sub
#check @FranklUnionClosed.star3Denom_pos
#print axioms FranklUnionClosed.star3Denom_pos
#check @FranklUnionClosed.cStar_lt_half
#print axioms FranklUnionClosed.cStar_lt_half
#check @FranklUnionClosed.star3ALow
#print axioms FranklUnionClosed.star3ALow
#check @FranklUnionClosed.star3AHigh
#print axioms FranklUnionClosed.star3AHigh
#check @FranklUnionClosed.star3ALow_isMod
#print axioms FranklUnionClosed.star3ALow_isMod
#check @FranklUnionClosed.star3AHigh_isMod
#print axioms FranklUnionClosed.star3AHigh_isMod
#check @FranklUnionClosed.star3ALow_card
#print axioms FranklUnionClosed.star3ALow_card
#check @FranklUnionClosed.star3AHigh_card
#print axioms FranklUnionClosed.star3AHigh_card
#check @FranklUnionClosed.star3ALow_freq_apex
#print axioms FranklUnionClosed.star3ALow_freq_apex
#check @FranklUnionClosed.star3AHigh_freq_apex
#print axioms FranklUnionClosed.star3AHigh_freq_apex
#check @FranklUnionClosed.star3ALow_freq_leaf
#print axioms FranklUnionClosed.star3ALow_freq_leaf
#check @FranklUnionClosed.star3AHigh_freq_leaf
#print axioms FranklUnionClosed.star3AHigh_freq_leaf
#check @FranklUnionClosed.star3_modUpperBound
#print axioms FranklUnionClosed.star3_modUpperBound
#check @FranklUnionClosed.star3LeafWeight
#print axioms FranklUnionClosed.star3LeafWeight
#check @FranklUnionClosed.star3ApexWeight
#print axioms FranklUnionClosed.star3ApexWeight
#check @FranklUnionClosed.star3Weight
#print axioms FranklUnionClosed.star3Weight
#check @FranklUnionClosed.isWeightSimplex_star3Weight
#print axioms FranklUnionClosed.isWeightSimplex_star3Weight
#check @FranklUnionClosed.star3ChainResidual
#print axioms FranklUnionClosed.star3ChainResidual
#check @FranklUnionClosed.star3Flow
#print axioms FranklUnionClosed.star3Flow
#check @FranklUnionClosed.star3_modLowerBound
#print axioms FranklUnionClosed.star3_modLowerBound
#check @FranklUnionClosed.star3_hasExactModValue
#print axioms FranklUnionClosed.star3_hasExactModValue
#check @FranklUnionClosed.star3_exact_values_k4_to_k9
#print axioms FranklUnionClosed.star3_exact_values_k4_to_k9
#check @FranklUnionClosed.fcMod_3_quadratic_separation
#print axioms FranklUnionClosed.fcMod_3_quadratic_separation
#check @FranklUnionClosed.fcMod_3_4_exact
#print axioms FranklUnionClosed.fcMod_3_4_exact
#check @FranklUnionClosed.b7Missing
#print axioms FranklUnionClosed.b7Missing
#check @FranklUnionClosed.b7Triples
#print axioms FranklUnionClosed.b7Triples
#check @FranklUnionClosed.b7Closure
#print axioms FranklUnionClosed.b7Closure
#check @FranklUnionClosed.b7DualC29
#print axioms FranklUnionClosed.b7DualC29
#check @FranklUnionClosed.b7DualC25
#print axioms FranklUnionClosed.b7DualC25
#check @FranklUnionClosed.b7Triples_card
#print axioms FranklUnionClosed.b7Triples_card
#check @FranklUnionClosed.b7Closure_isUnionClosed
#print axioms FranklUnionClosed.b7Closure_isUnionClosed
#check @FranklUnionClosed.b7Triples_subset_b7Closure
#print axioms FranklUnionClosed.b7Triples_subset_b7Closure
#check @FranklUnionClosed.b7Closure_generated
#print axioms FranklUnionClosed.b7Closure_generated
#check @FranklUnionClosed.b7Dual_isMod
#print axioms FranklUnionClosed.b7Dual_isMod
#check @FranklUnionClosed.b7_modUpperBound
#print axioms FranklUnionClosed.b7_modUpperBound
#check @FranklUnionClosed.b7GensMasks
#print axioms FranklUnionClosed.b7GensMasks
#check @FranklUnionClosed.b7FlowArcs
#print axioms FranklUnionClosed.b7FlowArcs
#check @FranklUnionClosed.b7ExcessInt
#print axioms FranklUnionClosed.b7ExcessInt
#check @FranklUnionClosed.b7_flow_verified
#print axioms FranklUnionClosed.b7_flow_verified
#check @FranklUnionClosed.b7_modLowerBound
#print axioms FranklUnionClosed.b7_modLowerBound
#check @FranklUnionClosed.b7_hasExactModValue
#print axioms FranklUnionClosed.b7_hasExactModValue
#check @FranklUnionClosed.eight_triples_fin5_modLowerBound_half
#print axioms FranklUnionClosed.eight_triples_fin5_modLowerBound_half
#check @FranklUnionClosed.fcMod_3_5_exact
#print axioms FranklUnionClosed.fcMod_3_5_exact
#check @FranklUnionClosed.fanoGensMasks
#print axioms FranklUnionClosed.fanoGensMasks
#check @FranklUnionClosed.fanoBlocks
#print axioms FranklUnionClosed.fanoBlocks
#check @FranklUnionClosed.fanoHyperovals
#print axioms FranklUnionClosed.fanoHyperovals
#check @FranklUnionClosed.fanoClosure
#print axioms FranklUnionClosed.fanoClosure
#check @FranklUnionClosed.fanoCut121
#print axioms FranklUnionClosed.fanoCut121
#check @FranklUnionClosed.fanoHyperovals_card
#print axioms FranklUnionClosed.fanoHyperovals_card
#check @FranklUnionClosed.fano_basic_counts
#print axioms FranklUnionClosed.fano_basic_counts
#check @FranklUnionClosed.fanoClosure_isUnionClosed
#print axioms FranklUnionClosed.fanoClosure_isUnionClosed
#check @FranklUnionClosed.fanoBlocks_subset_fanoClosure
#print axioms FranklUnionClosed.fanoBlocks_subset_fanoClosure
#check @FranklUnionClosed.fanoClosure_generated
#print axioms FranklUnionClosed.fanoClosure_generated
#check @FranklUnionClosed.fanoCut121_isMod
#print axioms FranklUnionClosed.fanoCut121_isMod
#check @FranklUnionClosed.fano_modUpperBound_60_121
#print axioms FranklUnionClosed.fano_modUpperBound_60_121
#check @FranklUnionClosed.fanoModFlowTree
#print axioms FranklUnionClosed.fanoModFlowTree
#check @FranklUnionClosed.fanoModExcessInt
#print axioms FranklUnionClosed.fanoModExcessInt
#check @FranklUnionClosed.fanoMod_flow_verified
#print axioms FranklUnionClosed.fanoMod_flow_verified
#check @FranklUnionClosed.fano_modLowerBound_60_121
#print axioms FranklUnionClosed.fano_modLowerBound_60_121
#check @FranklUnionClosed.fano_hasExactModValue
#print axioms FranklUnionClosed.fano_hasExactModValue
#check @FranklUnionClosed.fano_hyperoval_pair_ineq
#print axioms FranklUnionClosed.fano_hyperoval_pair_ineq
#check @FranklUnionClosed.fanoHypMasks
#print axioms FranklUnionClosed.fanoHypMasks
#check @FranklUnionClosed.fanoUcmExcessInt
#print axioms FranklUnionClosed.fanoUcmExcessInt
#check @FranklUnionClosed.fanoUcmFlowTree
#print axioms FranklUnionClosed.fanoUcmFlowTree
#check @FranklUnionClosed.fanoUcm_flow_verified
#print axioms FranklUnionClosed.fanoUcm_flow_verified
#check @FranklUnionClosed.fano_ucmLowerBound_half
#print axioms FranklUnionClosed.fano_ucmLowerBound_half
#check @FranklUnionClosed.fano_hasExactUCMValue
#print axioms FranklUnionClosed.fano_hasExactUCMValue
#check @FranklUnionClosed.fano_isFC
#print axioms FranklUnionClosed.fano_isFC
#check @FranklUnionClosed.ag23GensMasks
#print axioms FranklUnionClosed.ag23GensMasks
#check @FranklUnionClosed.ag23Blocks
#print axioms FranklUnionClosed.ag23Blocks
#check @FranklUnionClosed.ag23_is_steiner_triple_system
#print axioms FranklUnionClosed.ag23_is_steiner_triple_system
#check @FranklUnionClosed.ag23MaskInClosure
#print axioms FranklUnionClosed.ag23MaskInClosure
#check @FranklUnionClosed.ag23Closure
#print axioms FranklUnionClosed.ag23Closure
#check @FranklUnionClosed.mem_ag23Closure_iff
#print axioms FranklUnionClosed.mem_ag23Closure_iff
#check @FranklUnionClosed.ag23Closure_isUnionClosed
#print axioms FranklUnionClosed.ag23Closure_isUnionClosed
#check @FranklUnionClosed.ag23Closure_generated
#print axioms FranklUnionClosed.ag23Closure_generated
#check @FranklUnionClosed.ag23_closure_size_197
#print axioms FranklUnionClosed.ag23_closure_size_197
#check @FranklUnionClosed.ag23Q0
#print axioms FranklUnionClosed.ag23Q0
#check @FranklUnionClosed.ag23Q1
#print axioms FranklUnionClosed.ag23Q1
#check @FranklUnionClosed.ag23Q2
#print axioms FranklUnionClosed.ag23Q2
#check @FranklUnionClosed.ag23Q3
#print axioms FranklUnionClosed.ag23Q3
#check @FranklUnionClosed.ag23FlowTree
#print axioms FranklUnionClosed.ag23FlowTree
#check @FranklUnionClosed.ag23ExcessInt
#print axioms FranklUnionClosed.ag23ExcessInt
#check @FranklUnionClosed.ag23_flow_verified
#print axioms FranklUnionClosed.ag23_flow_verified
#check @FranklUnionClosed.ag23_modLowerBound_half
#print axioms FranklUnionClosed.ag23_modLowerBound_half
#check @FranklUnionClosed.ag23_hasExactModValue
#print axioms FranklUnionClosed.ag23_hasExactModValue
#check @FranklUnionClosed.ag23_hasExactUCMValue
#print axioms FranklUnionClosed.ag23_hasExactUCMValue
#check @FranklUnionClosed.ag23_isFC
#print axioms FranklUnionClosed.ag23_isFC
#check @FranklUnionClosed.steiner_sts7_vs_sts9_phase_transition
#print axioms FranklUnionClosed.steiner_sts7_vs_sts9_phase_transition

/-! ## MinimaxAndCodim2.lean (47 public declarations) -/
#check @FranklUnionClosed.spanning_base_monotone
#print axioms FranklUnionClosed.spanning_base_monotone
#check @FranklUnionClosed.picardMinWitness
#print axioms FranklUnionClosed.picardMinWitness
#check @FranklUnionClosed.picardMinWitness_isMod
#print axioms FranklUnionClosed.picardMinWitness_isMod
#check @FranklUnionClosed.picardMinWitness_card
#print axioms FranklUnionClosed.picardMinWitness_card
#check @FranklUnionClosed.picardMinWitness_freq
#print axioms FranklUnionClosed.picardMinWitness_freq
#check @FranklUnionClosed.baseMin_modLowerBound
#print axioms FranklUnionClosed.baseMin_modLowerBound
#check @FranklUnionClosed.baseMin_modUpperBound
#print axioms FranklUnionClosed.baseMin_modUpperBound
#check @FranklUnionClosed.baseMin_hasExactModValue
#print axioms FranklUnionClosed.baseMin_hasExactModValue
#check @FranklUnionClosed.baseMin_unique_mod_minimizer
#print axioms FranklUnionClosed.baseMin_unique_mod_minimizer
#check @FranklUnionClosed.k2_spanning_base_mod_tie
#print axioms FranklUnionClosed.k2_spanning_base_mod_tie
#check @FranklUnionClosed.cyclicInterval
#print axioms FranklUnionClosed.cyclicInterval
#check @FranklUnionClosed.subcubeMod
#print axioms FranklUnionClosed.subcubeMod
#check @FranklUnionClosed.subcubeModPlus
#print axioms FranklUnionClosed.subcubeModPlus
#check @FranklUnionClosed.baseMin_ucmUpperBound_subcube
#print axioms FranklUnionClosed.baseMin_ucmUpperBound_subcube
#check @FranklUnionClosed.baseMin_ucmPlusUpperBound_subcube
#print axioms FranklUnionClosed.baseMin_ucmPlusUpperBound_subcube
#check @FranklUnionClosed.baseMin_ucmPlusUpperBound_full
#print axioms FranklUnionClosed.baseMin_ucmPlusUpperBound_full
#check @FranklUnionClosed.baseSubcubeExcess
#print axioms FranklUnionClosed.baseSubcubeExcess
#check @FranklUnionClosed.minima_spectrum_k2_to_k8
#print axioms FranklUnionClosed.minima_spectrum_k2_to_k8
#check @FranklUnionClosed.k8SixSets
#print axioms FranklUnionClosed.k8SixSets
#check @FranklUnionClosed.k8Closure25
#print axioms FranklUnionClosed.k8Closure25
#check @FranklUnionClosed.k8SubcubeMod
#print axioms FranklUnionClosed.k8SubcubeMod
#check @FranklUnionClosed.k8Closure25_isUnionClosed
#print axioms FranklUnionClosed.k8Closure25_isUnionClosed
#check @FranklUnionClosed.k8SubcubeMod_isUCM
#print axioms FranklUnionClosed.k8SubcubeMod_isUCM
#check @FranklUnionClosed.k8Closure25_generated
#print axioms FranklUnionClosed.k8Closure25_generated
#check @FranklUnionClosed.k8SubcubeMod_card_coatom
#print axioms FranklUnionClosed.k8SubcubeMod_card_coatom
#check @FranklUnionClosed.k8SubcubeMod_freq_coatom
#print axioms FranklUnionClosed.k8SubcubeMod_freq_coatom
#check @FranklUnionClosed.k8SubcubeMod_card_codim2
#print axioms FranklUnionClosed.k8SubcubeMod_card_codim2
#check @FranklUnionClosed.k8SubcubeMod_freq_codim2
#print axioms FranklUnionClosed.k8SubcubeMod_freq_codim2
#check @FranklUnionClosed.k8Graph3K2
#print axioms FranklUnionClosed.k8Graph3K2
#check @FranklUnionClosed.k8GraphP3K2
#print axioms FranklUnionClosed.k8GraphP3K2
#check @FranklUnionClosed.k8GraphK13
#print axioms FranklUnionClosed.k8GraphK13
#check @FranklUnionClosed.k8GraphP4
#print axioms FranklUnionClosed.k8GraphP4
#check @FranklUnionClosed.k8GraphK3
#print axioms FranklUnionClosed.k8GraphK3
#check @FranklUnionClosed.k8_five_orbits_farkas_certs
#print axioms FranklUnionClosed.k8_five_orbits_farkas_certs
#check @FranklUnionClosed.k8_eight_coatom_only_suffices
#print axioms FranklUnionClosed.k8_eight_coatom_only_suffices
#check @FranklUnionClosed.k8_three_edge_graph_classification
#print axioms FranklUnionClosed.k8_three_edge_graph_classification
#check @FranklUnionClosed.k8_all_25_sixSets_not_isFC
#print axioms FranklUnionClosed.k8_all_25_sixSets_not_isFC
#check @FranklUnionClosed.moduleA173
#print axioms FranklUnionClosed.moduleA173
#check @FranklUnionClosed.moduleA293
#print axioms FranklUnionClosed.moduleA293
#check @FranklUnionClosed.moduleA173_isUCM
#print axioms FranklUnionClosed.moduleA173_isUCM
#check @FranklUnionClosed.moduleA173_card
#print axioms FranklUnionClosed.moduleA173_card
#check @FranklUnionClosed.moduleA173_freq
#print axioms FranklUnionClosed.moduleA173_freq
#check @FranklUnionClosed.k9_u79_moduleA173_refutation
#print axioms FranklUnionClosed.k9_u79_moduleA173_refutation
#check @FranklUnionClosed.k9_moduleA293_comparison
#print axioms FranklUnionClosed.k9_moduleA293_comparison
#check @FranklUnionClosed.k5_coatoms_isFC
#print axioms FranklUnionClosed.k5_coatoms_isFC
#check @FranklUnionClosed.moduleA38
#print axioms FranklUnionClosed.moduleA38
#check @FranklUnionClosed.k6_coatoms_not_isFC
#print axioms FranklUnionClosed.k6_coatoms_not_isFC

/-! ## CrossFiberSeesaw.lean (45 public declarations) -/
#check @FranklUnionClosed.pureTrace
#print axioms FranklUnionClosed.pureTrace
#check @FranklUnionClosed.emptyFreeTrace
#print axioms FranklUnionClosed.emptyFreeTrace
#check @FranklUnionClosed.M0
#print axioms FranklUnionClosed.M0
#check @FranklUnionClosed.MPlus
#print axioms FranklUnionClosed.MPlus
#check @FranklUnionClosed.mem_pureTrace_iff
#print axioms FranklUnionClosed.mem_pureTrace_iff
#check @FranklUnionClosed.empty_mem_pureTrace
#print axioms FranklUnionClosed.empty_mem_pureTrace
#check @FranklUnionClosed.pureTrace_isUnionClosed
#print axioms FranklUnionClosed.pureTrace_isUnionClosed
#check @FranklUnionClosed.card_eq_M0_add_MPlus
#print axioms FranklUnionClosed.card_eq_M0_add_MPlus
#check @FranklUnionClosed.fiber_isUCMPlus_of_mem_emptyFreeTrace
#print axioms FranklUnionClosed.fiber_isUCMPlus_of_mem_emptyFreeTrace
#check @FranklUnionClosed.fiber_subset_union_pureTrace
#print axioms FranklUnionClosed.fiber_subset_union_pureTrace
#check @FranklUnionClosed.fiberCard_mono_on_pureTrace
#print axioms FranklUnionClosed.fiberCard_mono_on_pureTrace
#check @FranklUnionClosed.IsUpset
#print axioms FranklUnionClosed.IsUpset
#check @FranklUnionClosed.superlevel
#print axioms FranklUnionClosed.superlevel
#check @FranklUnionClosed.superlevel_isUpset_and_isUnionClosed
#print axioms FranklUnionClosed.superlevel_isUpset_and_isUnionClosed
#check @FranklUnionClosed.pureTrace_upset_layer_cake
#print axioms FranklUnionClosed.pureTrace_upset_layer_cake
#check @FranklUnionClosed.upset_frankl_boolean_cube
#print axioms FranklUnionClosed.upset_frankl_boolean_cube
#check @FranklUnionClosed.upset_frankl_of_singleton_mem
#print axioms FranklUnionClosed.upset_frankl_of_singleton_mem
#check @FranklUnionClosed.upset_frankl_card_universe_le_four
#print axioms FranklUnionClosed.upset_frankl_card_universe_le_four
#check @FranklUnionClosed.upset_frankl_all_w3_bases
#print axioms FranklUnionClosed.upset_frankl_all_w3_bases
#check @FranklUnionClosed.upset_frankl_all_w4_bases
#print axioms FranklUnionClosed.upset_frankl_all_w4_bases
#check @FranklUnionClosed.allRange256
#print axioms FranklUnionClosed.allRange256
#check @FranklUnionClosed.countPRange256
#print axioms FranklUnionClosed.countPRange256
#check @FranklUnionClosed.allRange256_eq_true_iff
#print axioms FranklUnionClosed.allRange256_eq_true_iff
#check @FranklUnionClosed.w3IsUCBase
#print axioms FranklUnionClosed.w3IsUCBase
#check @FranklUnionClosed.w3IsUpset
#print axioms FranklUnionClosed.w3IsUpset
#check @FranklUnionClosed.w3AtomWorksOnUpset
#print axioms FranklUnionClosed.w3AtomWorksOnUpset
#check @FranklUnionClosed.w3BaseHasSingleAtomUpsetFrankl
#print axioms FranklUnionClosed.w3BaseHasSingleAtomUpsetFrankl
#check @FranklUnionClosed.upset_frankl_all_w3_bases_bitmask
#print axioms FranklUnionClosed.upset_frankl_all_w3_bases_bitmask
#check @FranklUnionClosed.two_regime_seesaw_bound
#print axioms FranklUnionClosed.two_regime_seesaw_bound
#check @FranklUnionClosed.two_regime_seesaw_M0_lower
#print axioms FranklUnionClosed.two_regime_seesaw_M0_lower
#check @FranklUnionClosed.twoE3
#print axioms FranklUnionClosed.twoE3
#check @FranklUnionClosed.twoS3
#print axioms FranklUnionClosed.twoS3
#check @FranklUnionClosed.twoS3_eq
#print axioms FranklUnionClosed.twoS3_eq
#check @FranklUnionClosed.ucm3_complete_spectrum
#print axioms FranklUnionClosed.ucm3_complete_spectrum
#check @FranklUnionClosed.k3_seesaw_constant_fraction
#print axioms FranklUnionClosed.k3_seesaw_constant_fraction
#check @FranklUnionClosed.pairwise_excess_k3_forces_empty_and_singleton
#print axioms FranklUnionClosed.pairwise_excess_k3_forces_empty_and_singleton
#check @FranklUnionClosed.all_universe_minimality_19
#print axioms FranklUnionClosed.all_universe_minimality_19
#check @FranklUnionClosed.familyOfFibers
#print axioms FranklUnionClosed.familyOfFibers
#check @FranklUnionClosed.decodeFam3
#print axioms FranklUnionClosed.decodeFam3
#check @FranklUnionClosed.witnessF19Spec
#print axioms FranklUnionClosed.witnessF19Spec
#check @FranklUnionClosed.witnessF19
#print axioms FranklUnionClosed.witnessF19
#check @FranklUnionClosed.witnessF19_certified
#print axioms FranklUnionClosed.witnessF19_certified
#check @FranklUnionClosed.witnessF21Spec
#print axioms FranklUnionClosed.witnessF21Spec
#check @FranklUnionClosed.witnessF21
#print axioms FranklUnionClosed.witnessF21
#check @FranklUnionClosed.witnessF21_certified
#print axioms FranklUnionClosed.witnessF21_certified
#check @FranklUnionClosed.witnessF29Spec
#print axioms FranklUnionClosed.witnessF29Spec
#check @FranklUnionClosed.witnessF29
#print axioms FranklUnionClosed.witnessF29
#check @FranklUnionClosed.witnessF29_certified
#print axioms FranklUnionClosed.witnessF29_certified
