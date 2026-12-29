import Erdos287
import Erdos287PrimeTheory

set_option pp.fullNames true
set_option pp.explicit true
#print axioms Erdos287.vpLayer_one_eq_firstLayer
#check @Erdos287.vpLayer_one_eq_firstLayer
#print axioms Erdos287.vpLayer_two_eq_secondLayer
#check @Erdos287.vpLayer_two_eq_secondLayer
#print axioms Erdos287.vpLayer_not_dvd
#check @Erdos287.vpLayer_not_dvd
#print axioms Erdos287.vpLayer_empty_of_gt
#check @Erdos287.vpLayer_empty_of_gt
#print axioms Erdos287.vpLayer_image_eq_filter
#check @Erdos287.vpLayer_image_eq_filter
#print axioms Erdos287.vpLayer_mass_eq_slice
#check @Erdos287.vpLayer_mass_eq_slice
#print axioms Erdos287.vp_slice_sum
#check @Erdos287.vp_slice_sum
#print axioms Erdos287.vpLayer_clear_denom
#check @Erdos287.vpLayer_clear_denom
#print axioms Erdos287.vpLayer_tail_regular
#check @Erdos287.vpLayer_tail_regular
#print axioms Erdos287.vpLayer_top_zero_mod_p
#check @Erdos287.vpLayer_top_zero_mod_p
#print axioms Erdos287.vpLayer_layer_congruence
#check @Erdos287.vpLayer_layer_congruence
#print axioms Erdos287.exists_inv_eq_in_consecutive
#check @Erdos287.exists_inv_eq_in_consecutive
#print axioms Erdos287.single_omission_of_consecutive_ge_p
#check @Erdos287.single_omission_of_consecutive_ge_p
#print axioms Erdos287.high_band_rows_disjoint
#check @Erdos287.high_band_rows_disjoint
#print axioms Erdos287.high_band_no_vp2
#check @Erdos287.high_band_no_vp2
#print axioms Erdos287.medium_band_vp2_disjoint_other
#check @Erdos287.medium_band_vp2_disjoint_other
#print axioms Erdos287.two_prime_shared_mass_le
#check @Erdos287.two_prime_shared_mass_le
#print axioms Erdos287.even_omissions_no_adjacent
#check @Erdos287.even_omissions_no_adjacent
#print axioms Erdos287.even_omissions_keep_neighbors
#check @Erdos287.even_omissions_keep_neighbors
#print axioms Erdos287.row_omission_mass_le
#check @Erdos287.row_omission_mass_le
#print axioms Erdos287.reciprocalMass_union_le
#check @Erdos287.reciprocalMass_union_le
#print axioms Erdos287.reciprocalMass_biUnion_le
#check @Erdos287.reciprocalMass_biUnion_le
#print axioms Erdos287.even_omissions_union_mass_le
#check @Erdos287.even_omissions_union_mass_le
#print axioms Erdos287.row_mass_factor
#check @Erdos287.row_mass_factor
#print axioms Erdos287.cofactor_harmonic_le
#check @Erdos287.cofactor_harmonic_le
#print axioms Erdos287.band_row_mass_le_mertens
#check @Erdos287.band_row_mass_le_mertens
#print axioms Erdos287.single_row_const_k_mass_le
#check @Erdos287.single_row_const_k_mass_le
#print axioms Erdos287.dsh_band_mass_obstruction
#check @Erdos287.dsh_band_mass_obstruction
#print axioms Erdos287.dsh_mass_le_sum_sq
#check @Erdos287.dsh_mass_le_sum_sq
#print axioms Erdos287.constraint_bits_le_card_mul_log
#check @Erdos287.constraint_bits_le_card_mul_log
#print axioms Erdos287.entropy_dominates_constraint_bits
#check @Erdos287.entropy_dominates_constraint_bits
#print axioms Erdos287.parity_omission_leaves_positive_slack
#check @Erdos287.parity_omission_leaves_positive_slack
#print axioms Erdos287.gap_two_pair_mass_lb
#check @Erdos287.gap_two_pair_mass_lb
#print axioms Erdos287.mem_gapDivSet_iff
#check @Erdos287.mem_gapDivSet_iff
#print axioms Erdos287.gapDivSet_eq_product
#check @Erdos287.gapDivSet_eq_product
#print axioms Erdos287.card_gapDivSet
#check @Erdos287.card_gapDivSet
#print axioms Erdos287.rowDivSet_dvd_diff
#check @Erdos287.rowDivSet_dvd_diff
#print axioms Erdos287.colDivSet_dvd_diff
#check @Erdos287.colDivSet_dvd_diff
#print axioms Erdos287.finset_card_sub_one_mul_le
#check @Erdos287.finset_card_sub_one_mul_le
#print axioms Erdos287.rowDivSet_spacing_le
#check @Erdos287.rowDivSet_spacing_le
#print axioms Erdos287.colDivSet_spacing_le
#check @Erdos287.colDivSet_spacing_le
#print axioms Erdos287.two_le_rowDivSet_le_Xspan
#check @Erdos287.two_le_rowDivSet_le_Xspan
#print axioms Erdos287.two_le_colDivSet_le_Yspan
#check @Erdos287.two_le_colDivSet_le_Yspan
#print axioms Erdos287.Xspan_lt_gap00
#check @Erdos287.Xspan_lt_gap00
#print axioms Erdos287.Yspan_lt_gapmm
#check @Erdos287.Yspan_lt_gapmm
#print axioms Erdos287.gap00_mul_m_succ_le_Y0
#check @Erdos287.gap00_mul_m_succ_le_Y0
#print axioms Erdos287.gapmm_mul_m_succ_le_Ym
#check @Erdos287.gapmm_mul_m_succ_le_Ym
#print axioms Erdos287.Xspan_mul_m_succ_lt_Ym
#check @Erdos287.Xspan_mul_m_succ_lt_Ym
#print axioms Erdos287.Yspan_mul_m_succ_lt_Ym
#check @Erdos287.Yspan_mul_m_succ_lt_Ym
#print axioms Erdos287.gap00_amgm_bound
#check @Erdos287.gap00_amgm_bound
#print axioms Erdos287.gap00_amgm_sq_bound
#check @Erdos287.gap00_amgm_sq_bound
#print axioms Erdos287.large_div_row_card_le
#check @Erdos287.large_div_row_card_le
#print axioms Erdos287.large_div_col_card_le
#check @Erdos287.large_div_col_card_le
#print axioms Erdos287.large_div_gap_card_le
#check @Erdos287.large_div_gap_card_le
#print axioms Erdos287.large_div_unique
#check @Erdos287.large_div_unique
#print axioms Erdos287.card_gapDivSet_le_m_of_row_le_one
#check @Erdos287.card_gapDivSet_le_m_of_row_le_one
#print axioms Erdos287.card_gapDivSet_le_m_of_col_le_one
#check @Erdos287.card_gapDivSet_le_m_of_col_le_one
#print axioms Erdos287.mul_le_mul_add_of_min_le
#check @Erdos287.mul_le_mul_add_of_min_le
#print axioms Erdos287.two_mul_le_mul_add_of_le
#check @Erdos287.two_mul_le_mul_add_of_le
#print axioms Erdos287.cauchy_ab_identity
#check @Erdos287.cauchy_ab_identity
#print axioms Erdos287.sum_log_prime_pow_dvd_le
#check @Erdos287.sum_log_prime_pow_dvd_le
#print axioms Erdos287.sum_rowDivSet_log_le
#check @Erdos287.sum_rowDivSet_log_le
#print axioms Erdos287.sum_colDivSet_log_le
#check @Erdos287.sum_colDivSet_log_le
#print axioms Erdos287.sum_row_add_col_log_le
#check @Erdos287.sum_row_add_col_log_le
#print axioms Erdos287.log_gap_large_prime_pow_le
#check @Erdos287.log_gap_large_prime_pow_le
#print axioms Erdos287.log_gap_sparse_prime_pow_le
#check @Erdos287.log_gap_sparse_prime_pow_le
#print axioms Erdos287.log_gap_singleton_prime_pow_le
#check @Erdos287.log_gap_singleton_prime_pow_le
#print axioms Erdos287.sum_log_gap_ge_m2_mul_min
#check @Erdos287.sum_log_gap_ge_m2_mul_min
#print axioms Erdos287.gcd_X_pair_lt_gap0
#check @Erdos287.gcd_X_pair_lt_gap0
#print axioms Erdos287.gcd_Y_pair_lt_gapm
#check @Erdos287.gcd_Y_pair_lt_gapm
#print axioms Erdos287.four_cycle_eq
#check @Erdos287.four_cycle_eq
#print axioms Erdos287.four_cycle_row_diff_eq
#check @Erdos287.four_cycle_row_diff_eq
#print axioms Erdos287.four_cycle_col_diff_eq
#check @Erdos287.four_cycle_col_diff_eq
#print axioms Erdos287.four_cycle_strict_order
#check @Erdos287.four_cycle_strict_order
#print axioms Erdos287.four_cycle_pairwise_ne
#check @Erdos287.four_cycle_pairwise_ne
#print axioms Erdos287.four_cycle_nondegenerate
#check @Erdos287.four_cycle_nondegenerate
#print axioms Erdos287.four_cycle_dvd_cross
#check @Erdos287.four_cycle_dvd_cross
#print axioms Erdos287.four_cycle_gcd_eq
#check @Erdos287.four_cycle_gcd_eq
#print axioms Erdos287.four_cycle_gcd_eq_corners
#check @Erdos287.four_cycle_gcd_eq_corners
#print axioms Erdos287.four_cycle_primitive_eq
#check @Erdos287.four_cycle_primitive_eq
#print axioms Erdos287.four_cycle_mod_sum
#check @Erdos287.four_cycle_mod_sum
#print axioms Erdos287.four_cycle_dvd_of_diag_dvd
#check @Erdos287.four_cycle_dvd_of_diag_dvd
#print axioms Erdos287.four_cycle_det3_zero
#check @Erdos287.four_cycle_det3_zero
#print axioms Erdos287.fin_amgm_pow
#check @Erdos287.fin_amgm_pow
#print axioms Erdos287.sum_adj_diff_telescope
#check @Erdos287.sum_adj_diff_telescope
#print axioms Erdos287.amgm_subseq_gcd_X_le
#check @Erdos287.amgm_subseq_gcd_X_le
#print axioms Erdos287.amgm_subseq_gcd_X_lt_gap
#check @Erdos287.amgm_subseq_gcd_X_lt_gap
#print axioms Erdos287.amgm_subseq_gcd_Y_le
#check @Erdos287.amgm_subseq_gcd_Y_le
#print axioms Erdos287.amgm_subseq_gcd_Y_lt_gap
#check @Erdos287.amgm_subseq_gcd_Y_lt_gap
#print axioms Erdos287.sum_adj_gcd_X_lt_gap00
#check @Erdos287.sum_adj_gcd_X_lt_gap00
#print axioms Erdos287.sum_adj_gcd_Y_lt_gapmm
#check @Erdos287.sum_adj_gcd_Y_lt_gapmm
#print axioms Erdos287.amgm_adj_gcd_X_le_Xspan
#check @Erdos287.amgm_adj_gcd_X_le_Xspan
#print axioms Erdos287.amgm_adj_gcd_X_lt_gap00
#check @Erdos287.amgm_adj_gcd_X_lt_gap00
#print axioms Erdos287.prod_adj_gcd_X_le_Xspan_pow
#check @Erdos287.prod_adj_gcd_X_le_Xspan_pow
#print axioms Erdos287.amgm_adj_gcd_Y_le_Yspan
#check @Erdos287.amgm_adj_gcd_Y_le_Yspan
#print axioms Erdos287.amgm_adj_gcd_Y_lt_gapmm
#check @Erdos287.amgm_adj_gcd_Y_lt_gapmm
#print axioms Erdos287.amgm_suffix_gcd_X_lt_gap
#check @Erdos287.amgm_suffix_gcd_X_lt_gap
#print axioms Erdos287.amgm_suffix_gcd_Y_lt_gap
#check @Erdos287.amgm_suffix_gcd_Y_lt_gap
#print axioms Erdos287.amgm_adj_gcd_X_log_lt
#check @Erdos287.amgm_adj_gcd_X_log_lt
#print axioms Erdos287.amgm_adj_gcd_Y_log_lt
#check @Erdos287.amgm_adj_gcd_Y_log_lt
#print axioms Erdos287.quad_form_identity
#check @Erdos287.quad_form_identity
#print axioms Erdos287.quad_form_le_m_mul_add
#check @Erdos287.quad_form_le_m_mul_add
#print axioms Erdos287.quad_form_le_half_m_sq
#check @Erdos287.quad_form_le_half_m_sq
#print axioms Erdos287.lgap_ne_zero
#check @Erdos287.lgap_ne_zero
#print axioms Erdos287.lgapPP_spec
#check @Erdos287.lgapPP_spec
#print axioms Erdos287.sum_lgapPP_log_eq_log_Lgap
#check @Erdos287.sum_lgapPP_log_eq_log_Lgap
#print axioms Erdos287.sum_lgapPP_dvd_eq_log
#check @Erdos287.sum_lgapPP_dvd_eq_log
#print axioms Erdos287.two_mul_card_strict_pairs
#check @Erdos287.two_mul_card_strict_pairs
#print axioms Erdos287.gapLogSum_eq_sum_lgapPP
#check @Erdos287.gapLogSum_eq_sum_lgapPP
#print axioms Erdos287.sum_lgapPP_row_pairs_le
#check @Erdos287.sum_lgapPP_row_pairs_le
#print axioms Erdos287.sum_lgapPP_col_pairs_le
#check @Erdos287.sum_lgapPP_col_pairs_le
#print axioms Erdos287.quad_Lgap_bound
#check @Erdos287.quad_Lgap_bound
#print axioms Erdos287.quad_Z_bound
#check @Erdos287.quad_Z_bound
#print axioms Erdos287.homogeneous_gap_forces_Lgap_and_Z
#check @Erdos287.homogeneous_gap_forces_Lgap_and_Z
#print axioms Erdos287.m_sq_le_card_divisors_Lgap
#check @Erdos287.m_sq_le_card_divisors_Lgap
#print axioms Erdos287.m_sq_le_max_gap
#check @Erdos287.m_sq_le_max_gap
#print axioms Erdos287.m_sq_le_Lgap
#check @Erdos287.m_sq_le_Lgap
#print axioms Erdos287.unique_top_prime_power_omitted
#check @Erdos287.unique_top_prime_power_omitted
#print axioms Erdos287.unique_top_prime_power_in_Ioc
#check @Erdos287.unique_top_prime_power_in_Ioc
#print axioms Erdos287.forced_omission_pins_neighbors
#check @Erdos287.forced_omission_pins_neighbors
#print axioms Erdos287.unique_top_prime_power_pins_neighbors
#check @Erdos287.unique_top_prime_power_pins_neighbors
#print axioms Erdos287.two_pow_unique_in_third_interval
#check @Erdos287.two_pow_unique_in_third_interval
#print axioms Erdos287.two_pow_forced_omission
#check @Erdos287.two_pow_forced_omission
#print axioms Erdos287.empty_top_layer_forced_omission
#check @Erdos287.empty_top_layer_forced_omission
#print axioms Erdos287.two_element_top_layer_forced_omission
#check @Erdos287.two_element_top_layer_forced_omission
#print axioms Erdos287.vp_cascade_step
#check @Erdos287.vp_cascade_step
#print axioms Erdos287.vp_cascade_unique_omitted
#check @Erdos287.vp_cascade_unique_omitted
#print axioms Erdos287.v2_layer_sum_eq_card
#check @Erdos287.v2_layer_sum_eq_card
#print axioms Erdos287.v2_cascade_card_even
#check @Erdos287.v2_cascade_card_even
#print axioms Erdos287.v2_second_top_layer_unique
#check @Erdos287.v2_second_top_layer_unique
#print axioms Erdos287.v2_top_two_layers_empty
#check @Erdos287.v2_top_two_layers_empty
#print axioms Erdos287.v2_third_top_layer_empty_low
#check @Erdos287.v2_third_top_layer_empty_low
#print axioms Erdos287.adjacent_forced_omission_contradiction
#check @Erdos287.adjacent_forced_omission_contradiction
#print axioms Erdos287.endpoint_forced_omission_contradiction
#check @Erdos287.endpoint_forced_omission_contradiction
#print axioms Erdos287.union_forced_omission_contradiction
#check @Erdos287.union_forced_omission_contradiction
#print axioms Erdos287.empty_row_multiple_forced_omitted
#check @Erdos287.empty_row_multiple_forced_omitted
#print axioms Erdos287.p_sq_minus_one_not_div_by_large_prime
#check @Erdos287.p_sq_minus_one_not_div_by_large_prime
#print axioms Erdos287.large_prime_not_dvd_top_pp
#check @Erdos287.large_prime_not_dvd_top_pp
#print axioms Erdos287.prime_power_layers_disjoint
#check @Erdos287.prime_power_layers_disjoint
#print axioms Erdos287.top_layers_pairwise_disjoint
#check @Erdos287.top_layers_pairwise_disjoint
#print axioms Erdos287.v2_single_omission_hits_any_target
#check @Erdos287.v2_single_omission_hits_any_target
#print axioms Erdos287.even_single_omission_of_consecutive_ge_2p
#check @Erdos287.even_single_omission_of_consecutive_ge_2p
#print axioms Erdos287.near_parity_no_adjacent_omissions
#check @Erdos287.near_parity_no_adjacent_omissions
#print axioms Erdos287.near_parity_repair_mass_le
#check @Erdos287.near_parity_repair_mass_le
#print axioms Erdos287.small_prime_repair_mass_le
#check @Erdos287.small_prime_repair_mass_le
#print axioms Erdos287PrimeTheory.actualCut_U_ge_one
#check @Erdos287PrimeTheory.actualCut_U_ge_one
#print axioms Erdos287PrimeTheory.shortPart_eq_add_convPart
#check @Erdos287PrimeTheory.shortPart_eq_add_convPart
#print axioms Erdos287PrimeTheory.shortPart_eq_convPart_of_gt
#check @Erdos287PrimeTheory.shortPart_eq_convPart_of_gt
#print axioms Erdos287PrimeTheory.smoothPart_mul_roughPart
#check @Erdos287PrimeTheory.smoothPart_mul_roughPart
#print axioms Erdos287PrimeTheory.smoothPart_pos
#check @Erdos287PrimeTheory.smoothPart_pos
#print axioms Erdos287PrimeTheory.roughPart_pos
#check @Erdos287PrimeTheory.roughPart_pos
#print axioms Erdos287PrimeTheory.smoothPart_dvd
#check @Erdos287PrimeTheory.smoothPart_dvd
#print axioms Erdos287PrimeTheory.roughPart_dvd
#check @Erdos287PrimeTheory.roughPart_dvd
#print axioms Erdos287PrimeTheory.prime_dvd_smoothPart_le
#check @Erdos287PrimeTheory.prime_dvd_smoothPart_le
#print axioms Erdos287PrimeTheory.isRough_roughPart
#check @Erdos287PrimeTheory.isRough_roughPart
#print axioms Erdos287PrimeTheory.smoothPart_coprime_roughPart
#check @Erdos287PrimeTheory.smoothPart_coprime_roughPart
#print axioms Erdos287PrimeTheory.smoothPart_of_rough
#check @Erdos287PrimeTheory.smoothPart_of_rough
#print axioms Erdos287PrimeTheory.rough_of_smoothPart_eq_one
#check @Erdos287PrimeTheory.rough_of_smoothPart_eq_one
#print axioms Erdos287PrimeTheory.isRough_iff_smoothPart_eq_one
#check @Erdos287PrimeTheory.isRough_iff_smoothPart_eq_one
#print axioms Erdos287PrimeTheory.smallMu_sq_eq_zero_of_not_smooth
#check @Erdos287PrimeTheory.smallMu_sq_eq_zero_of_not_smooth
#print axioms Erdos287PrimeTheory.convPart_eq_convPart_smoothPart
#check @Erdos287PrimeTheory.convPart_eq_convPart_smoothPart
#print axioms Erdos287PrimeTheory.shortPart_eq_convPart_smoothPart
#check @Erdos287PrimeTheory.shortPart_eq_convPart_smoothPart
#print axioms Erdos287PrimeTheory.convPart_one
#check @Erdos287PrimeTheory.convPart_one
#print axioms Erdos287PrimeTheory.convPart_of_rough
#check @Erdos287PrimeTheory.convPart_of_rough
#print axioms Erdos287PrimeTheory.shortPart_of_rough
#check @Erdos287PrimeTheory.shortPart_of_rough
#print axioms Erdos287PrimeTheory.shortPart_of_rough_gt
#check @Erdos287PrimeTheory.shortPart_of_rough_gt
#print axioms Erdos287PrimeTheory.convPart_of_le
#check @Erdos287PrimeTheory.convPart_of_le
#print axioms Erdos287PrimeTheory.convPart_of_smoothPart_le
#check @Erdos287PrimeTheory.convPart_of_smoothPart_le
#print axioms Erdos287PrimeTheory.shortPart_of_smoothPart_le
#check @Erdos287PrimeTheory.shortPart_of_smoothPart_le
#print axioms Erdos287PrimeTheory.shortPart_of_smoothPart_not_sqf
#check @Erdos287PrimeTheory.shortPart_of_smoothPart_not_sqf
#print axioms Erdos287PrimeTheory.convPart_abs_le_tau_smooth_sq
#check @Erdos287PrimeTheory.convPart_abs_le_tau_smooth_sq
#print axioms Erdos287PrimeTheory.convPart_abs_le_smoothCap
#check @Erdos287PrimeTheory.convPart_abs_le_smoothCap
#print axioms Erdos287PrimeTheory.shortPart_abs_le_smoothCap
#check @Erdos287PrimeTheory.shortPart_abs_le_smoothCap
#print axioms Erdos287PrimeTheory.smoothCap_le_three_tau_sq
#check @Erdos287PrimeTheory.smoothCap_le_three_tau_sq
#print axioms Erdos287PrimeTheory.smoothCap_nonneg
#check @Erdos287PrimeTheory.smoothCap_nonneg
#print axioms Erdos287PrimeTheory.term_convPart_rough_split
#check @Erdos287PrimeTheory.term_convPart_rough_split
#print axioms Erdos287PrimeTheory.term_convPart_three_split
#check @Erdos287PrimeTheory.term_convPart_three_split
#print axioms Erdos287PrimeTheory.term_typeI_eq_atom_add_conv
#check @Erdos287PrimeTheory.term_typeI_eq_atom_add_conv
#print axioms Erdos287PrimeTheory.high_shortSupport
#check @Erdos287PrimeTheory.high_shortSupport
#print axioms Erdos287PrimeTheory.typeI_high_eq_convPart_eventually
#check @Erdos287PrimeTheory.typeI_high_eq_convPart_eventually
#print axioms Erdos287PrimeTheory.typeI_high_rough_split_eventually
#check @Erdos287PrimeTheory.typeI_high_rough_split_eventually
#print axioms Erdos287PrimeTheory.typeI_high_three_split_eventually
#check @Erdos287PrimeTheory.typeI_high_three_split_eventually
#print axioms Erdos287PrimeTheory.row_k_swap
#check @Erdos287PrimeTheory.row_k_swap
#print axioms Erdos287PrimeTheory.roughTerm_k_swap
#check @Erdos287PrimeTheory.roughTerm_k_swap
#print axioms Erdos287PrimeTheory.typeI_high_k_swap_eventually
#check @Erdos287PrimeTheory.typeI_high_k_swap_eventually
#print axioms Erdos287PrimeTheory.smooth_one_row
#check @Erdos287PrimeTheory.smooth_one_row
#print axioms Erdos287PrimeTheory.smooth_companion_column
#check @Erdos287PrimeTheory.smooth_companion_column
#print axioms Erdos287PrimeTheory.smooth_convTypeI_bound
#check @Erdos287PrimeTheory.smooth_convTypeI_bound
#print axioms Erdos287PrimeTheory.smooth_column_le_harmonic
#check @Erdos287PrimeTheory.smooth_column_le_harmonic
#print axioms Erdos287PrimeTheory.smooth_harmonic_bound
#check @Erdos287PrimeTheory.smooth_harmonic_bound
#print axioms Erdos287PrimeTheory.smooth_harmonic_typeI_eventually
#check @Erdos287PrimeTheory.smooth_harmonic_typeI_eventually
#print axioms Erdos287PrimeTheory.smoothHarmonicWeight_le_s19
#check @Erdos287PrimeTheory.smoothHarmonicWeight_le_s19
#print axioms Erdos287PrimeTheory.smoothLightTail_of_lightTail
#check @Erdos287PrimeTheory.smoothLightTail_of_lightTail
#print axioms Erdos287PrimeTheory.typeI_from_smooth_harmonic
#check @Erdos287PrimeTheory.typeI_from_smooth_harmonic
#print axioms Erdos287PrimeTheory.smooth_harmonic_prime_finiteness
#check @Erdos287PrimeTheory.smooth_harmonic_prime_finiteness
#print axioms Erdos287PrimeTheory.split_high_prime_finiteness
#check @Erdos287PrimeTheory.split_high_prime_finiteness
#print axioms Erdos287PrimeTheory.three_split_high_prime_finiteness
#check @Erdos287PrimeTheory.three_split_high_prime_finiteness
#print axioms Erdos287PrimeTheory.negligible_finset_sum
#check @Erdos287PrimeTheory.negligible_finset_sum
#print axioms Erdos287PrimeTheory.term_finset_sum
#check @Erdos287PrimeTheory.term_finset_sum
#print axioms Erdos287PrimeTheory.bilinear_high_prime_finiteness
#check @Erdos287PrimeTheory.bilinear_high_prime_finiteness
