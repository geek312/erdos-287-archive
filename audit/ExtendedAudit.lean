import Paper287

set_option pp.fullNames true

-- Chains
#print axioms Paper287.Chains.mem_deletions
#check @Paper287.Chains.mem_deletions
#print axioms Paper287.Chains.Z_empty
#check @Paper287.Chains.Z_empty
#print axioms Paper287.Chains.Z_step
#check @Paper287.Chains.Z_step
#print axioms Paper287.Chains.transfer_vec
#check @Paper287.Chains.transfer_vec
#print axioms Paper287.Chains.transfer_interval
#check @Paper287.Chains.transfer_interval
#print axioms Paper287.Chains.Z_union
#check @Paper287.Chains.Z_union
#print axioms Paper287.Chains.run_subset
#check @Paper287.Chains.run_subset
#print axioms Paper287.Chains.runs_separated
#check @Paper287.Chains.runs_separated
#print axioms Paper287.Chains.runs_cover
#check @Paper287.Chains.runs_cover
#print axioms Paper287.Chains.Z_runs
#check @Paper287.Chains.Z_runs
#print axioms Paper287.Chains.mem_admissible
#check @Paper287.Chains.mem_admissible
#print axioms Paper287.Chains.frozen_factor
#check @Paper287.Chains.frozen_factor
#print axioms Paper287.Chains.chain_factorization
#check @Paper287.Chains.chain_factorization

-- Completion
#print axioms Paper287.Completion.nearest_between
#check @Paper287.Completion.nearest_between
#print axioms Paper287.Completion.divides_nearest
#check @Paper287.Completion.divides_nearest
#print axioms Paper287.Completion.missing_power
#check @Paper287.Completion.missing_power
#print axioms Paper287.Completion.many_bad_multiples
#check @Paper287.Completion.many_bad_multiples
#print axioms Paper287.Completion.completion_count
#check @Paper287.Completion.completion_count
#print axioms Paper287.Completion.card_bad_le
#check @Paper287.Completion.card_bad_le
#print axioms Paper287.Completion.energy_lower_bound
#check @Paper287.Completion.energy_lower_bound
#print axioms Paper287.Completion.high_frequency
#check @Paper287.Completion.high_frequency

-- Fourier
#print axioms Paper287.Fourier.inversion
#check @Paper287.Fourier.inversion
#print axioms Paper287.Fourier.norm_term
#check @Paper287.Fourier.norm_term
#print axioms Paper287.Fourier.discrepancy
#check @Paper287.Fourier.discrepancy
#print axioms Paper287.Fourier.all_targets
#check @Paper287.Fourier.all_targets
#print axioms Paper287.Fourier.cosine_decay
#check @Paper287.Fourier.cosine_decay
#print axioms Paper287.Fourier.response_le
#check @Paper287.Fourier.response_le
#print axioms Paper287.Fourier.leakage_le
#check @Paper287.Fourier.leakage_le
#print axioms Paper287.Fourier.inverse_subset_sums
#check @Paper287.Fourier.inverse_subset_sums

-- LayerDensity
#print axioms Paper287.Layers.mem_band
#check @Paper287.Layers.mem_band
#print axioms Paper287.Layers.reciprocal_limit
#check @Paper287.Layers.reciprocal_limit
#print axioms Paper287.Layers.coveredProportion_tendsto
#check @Paper287.Layers.coveredProportion_tendsto

-- Layers
#print axioms Paper287.Layers.phase_identity
#check @Paper287.Layers.phase_identity
#print axioms Paper287.Layers.mem_cofactors
#check @Paper287.Layers.mem_cofactors
#print axioms Paper287.Layers.mass_cofactors
#check @Paper287.Layers.mass_cofactors
#print axioms Paper287.Layers.coprime_commonDen
#check @Paper287.Layers.coprime_commonDen
#print axioms Paper287.Layers.denominator_criterion
#check @Paper287.Layers.denominator_criterion
#print axioms Paper287.Layers.denominator_cutoff
#check @Paper287.Layers.denominator_cutoff
#print axioms Paper287.Layers.disjoint_sites
#check @Paper287.Layers.disjoint_sites
#print axioms Paper287.Layers.card_sites
#check @Paper287.Layers.card_sites
#print axioms Paper287.Layers.coverage_error
#check @Paper287.Layers.coverage_error

-- Pressure
#print axioms Paper287.Pressure.partition_eq_sum
#check @Paper287.Pressure.partition_eq_sum
#print axioms Paper287.Pressure.partition_eq_Z
#check @Paper287.Pressure.partition_eq_Z
#print axioms Paper287.Pressure.partition_pos
#check @Paper287.Pressure.partition_pos
#print axioms Paper287.Pressure.pressure_deriv
#check @Paper287.Pressure.pressure_deriv
#print axioms Paper287.Pressure.variance_eq
#check @Paper287.Pressure.variance_eq
#print axioms Paper287.Pressure.mean_deriv
#check @Paper287.Pressure.mean_deriv
#print axioms Paper287.Pressure.finite_cumulants
#check @Paper287.Pressure.finite_cumulants
#print axioms Paper287.Pressure.variance_pos
#check @Paper287.Pressure.variance_pos
#print axioms Paper287.Pressure.pressure_second_pos
#check @Paper287.Pressure.pressure_second_pos
#print axioms Paper287.Pressure.chain_count
#check @Paper287.Pressure.chain_count
#print axioms Paper287.Pressure.mean_strictAnti
#check @Paper287.Pressure.mean_strictAnti
#print axioms Paper287.Pressure.tilt_estimate
#check @Paper287.Pressure.tilt_estimate
#print axioms Paper287.Pressure.finite_tilt
#check @Paper287.Pressure.finite_tilt

-- Quarter
#print axioms Paper287.quarter_asymptotic
#check @Paper287.quarter_asymptotic
#print axioms Paper287.exceptional_ratio
#check @Paper287.exceptional_ratio

-- Rounded
#print axioms Paper287.Rounded.oddLcm_valid
#check @Paper287.Rounded.oddLcm_valid
#print axioms Paper287.Rounded.weight_error
#check @Paper287.Rounded.weight_error
#print axioms Paper287.Rounded.total_error
#check @Paper287.Rounded.total_error
#print axioms Paper287.Rounded.exact_multiple
#check @Paper287.Rounded.exact_multiple
#print axioms Paper287.Rounded.mem_cofactors
#check @Paper287.Rounded.mem_cofactors
#print axioms Paper287.Rounded.true_congruence
#check @Paper287.Rounded.true_congruence
#print axioms Paper287.Rounded.weighted_imp_nearUnit
#check @Paper287.Rounded.weighted_imp_nearUnit
#print axioms Paper287.Rounded.family_inclusion
#check @Paper287.Rounded.family_inclusion
#print axioms Paper287.Rounded.family_card_le
#check @Paper287.Rounded.family_card_le
#print axioms Paper287.Rounded.partition_bound
#check @Paper287.Rounded.partition_bound
#print axioms Paper287.Rounded.log_card_bound
#check @Paper287.Rounded.log_card_bound
#print axioms Paper287.Rounded.mass_tendsto
#check @Paper287.Rounded.mass_tendsto
#print axioms Paper287.Rounded.rate_transfer
#check @Paper287.Rounded.rate_transfer
#print axioms Paper287.Rounded.two_pow_le_oddLcm
#check @Paper287.Rounded.two_pow_le_oddLcm
#print axioms Paper287.Rounded.oddLcm_large
#check @Paper287.Rounded.oddLcm_large
#print axioms Paper287.Rounded.paperY_bounds
#check @Paper287.Rounded.paperY_bounds
#print axioms Paper287.Rounded.paper_grid
#check @Paper287.Rounded.paper_grid
#print axioms Paper287.Rounded.paper_inclusion
#check @Paper287.Rounded.paper_inclusion
#print axioms Paper287.Rounded.paper_rate
#check @Paper287.Rounded.paper_rate

-- Scale
#print axioms Paper287.PrimeInput.supply
#check @Paper287.PrimeInput.supply
#print axioms Paper287.walls_power
#check @Paper287.walls_power
#print axioms Paper287.ratio_power
#check @Paper287.ratio_power

-- Thermodynamic
#print axioms Paper287.Thermodynamic.mu_ge
#check @Paper287.Thermodynamic.mu_ge
#print axioms Paper287.Thermodynamic.mu_mono
#check @Paper287.Thermodynamic.mu_mono
#print axioms Paper287.Thermodynamic.mu_eq
#check @Paper287.Thermodynamic.mu_eq
#print axioms Paper287.Thermodynamic.interval_comparison
#check @Paper287.Thermodynamic.interval_comparison
#print axioms Paper287.Thermodynamic.discrete_comparison
#check @Paper287.Thermodynamic.discrete_comparison
#print axioms Paper287.Thermodynamic.pressure_discretization
#check @Paper287.Thermodynamic.pressure_discretization
#print axioms Paper287.Thermodynamic.pressure_error
#check @Paper287.Thermodynamic.pressure_error
#print axioms Paper287.Thermodynamic.pressure_limit
#check @Paper287.Thermodynamic.pressure_limit

-- Tilted
#print axioms Paper287.Tilted.grid_mass
#check @Paper287.Tilted.grid_mass
#print axioms Paper287.Tilted.no_wrap
#check @Paper287.Tilted.no_wrap
#print axioms Paper287.Tilted.prob_eq
#check @Paper287.Tilted.prob_eq
#print axioms Paper287.Tilted.inversion
#check @Paper287.Tilted.inversion
#print axioms Paper287.Tilted.entropy_identity
#check @Paper287.Tilted.entropy_identity
#print axioms Paper287.Tilted.entropy_inversion
#check @Paper287.Tilted.entropy_inversion
#print axioms Paper287.Tilted.strictAnti_mean
#check @Paper287.Tilted.strictAnti_mean
#print axioms Paper287.Tilted.unique_tilt
#check @Paper287.Tilted.unique_tilt

-- Transfer
#print axioms Paper287.Transfer.independent_eq
#check @Paper287.Transfer.independent_eq
#print axioms Paper287.Transfer.mass_eq
#check @Paper287.Transfer.mass_eq
#print axioms Paper287.Transfer.partition_eq
#check @Paper287.Transfer.partition_eq
#print axioms Paper287.Transfer.lower_ratio
#check @Paper287.Transfer.lower_ratio
#print axioms Paper287.Transfer.endpoints_sparse
#check @Paper287.Transfer.endpoints_sparse
#print axioms Paper287.Transfer.typical_weight
#check @Paper287.Transfer.typical_weight
#print axioms Paper287.Transfer.typical_count
#check @Paper287.Transfer.typical_count
#print axioms Paper287.Transfer.recover_bulk
#check @Paper287.Transfer.recover_bulk
#print axioms Paper287.Transfer.card_weighted_lower
#check @Paper287.Transfer.card_weighted_lower
#print axioms Paper287.Transfer.entropy_lower
#check @Paper287.Transfer.entropy_lower
#print axioms Paper287.Transfer.pressure_shift
#check @Paper287.Transfer.pressure_shift
#print axioms Paper287.Transfer.rates_of_bulk
#check @Paper287.Transfer.rates_of_bulk
#print axioms Paper287.Transfer.rounding_cost
#check @Paper287.Transfer.rounding_cost
#print axioms Paper287.Transfer.typical_residual
#check @Paper287.Transfer.typical_residual
#print axioms Paper287.Transfer.fill_of_cleared
#check @Paper287.Transfer.fill_of_cleared
#print axioms Paper287.Transfer.bulk_of_reservoir
#check @Paper287.Transfer.bulk_of_reservoir
#print axioms Paper287.Transfer.endpoint_pressure
#check @Paper287.Transfer.endpoint_pressure
#print axioms Paper287.Transfer.unweighted_of_weighted
#check @Paper287.Transfer.unweighted_of_weighted
#print axioms Paper287.Transfer.sparse_rates
#check @Paper287.Transfer.sparse_rates

-- Walls
#print axioms Paper287.cover_iff
#check @Paper287.cover_iff
#print axioms Paper287.domain_walls_general
#check @Paper287.domain_walls_general
#print axioms Paper287.no_large_prime_multiple
#check @Paper287.no_large_prime_multiple
#print axioms Paper287.wall_mass
#check @Paper287.wall_mass
#print axioms Paper287.correction_bound
#check @Paper287.correction_bound
#print axioms Paper287.wall_ceiling
#check @Paper287.wall_ceiling

-- Windows
#print axioms Paper287.window_charge
#check @Paper287.window_charge
#print axioms Paper287.window_multiplicity
#check @Paper287.window_multiplicity
#print axioms Paper287.robust_walls
#check @Paper287.robust_walls
#print axioms Paper287.exceptions_empty
#check @Paper287.exceptions_empty
#print axioms Paper287.exact_walls
#check @Paper287.exact_walls
#print axioms Paper287.good_density
#check @Paper287.good_density
#print axioms Paper287.robust_quarter
#check @Paper287.robust_quarter
