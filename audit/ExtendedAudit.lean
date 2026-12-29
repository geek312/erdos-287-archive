import Paper287

set_option pp.fullNames true

-- BinaryChoice
#print axioms Paper287.BinaryChoice.cap_small
#check @Paper287.BinaryChoice.cap_small
#print axioms Paper287.BinaryChoice.exists_reserve
#check @Paper287.BinaryChoice.exists_reserve
#print axioms Paper287.BinaryChoice.eventual
#check @Paper287.BinaryChoice.eventual

-- BulkBounds
#print axioms Paper287.BulkBounds.cutoffs
#check @Paper287.BulkBounds.cutoffs
#print axioms Paper287.BulkBounds.grid_width
#check @Paper287.BulkBounds.grid_width
#print axioms Paper287.BulkBounds.nonempty
#check @Paper287.BulkBounds.nonempty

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

-- Construction
#print axioms Paper287.Construction.smooth_mass_zero
#check @Paper287.Construction.smooth_mass_zero
#print axioms Paper287.Construction.window
#check @Paper287.Construction.window
#print axioms Paper287.Construction.weighted_and_unweighted
#check @Paper287.Construction.weighted_and_unweighted
#print axioms Paper287.Construction.unweighted_rate
#check @Paper287.Construction.unweighted_rate
#print axioms Paper287.Construction.available
#check @Paper287.Construction.available
#print axioms Paper287.Construction.both_rates
#check @Paper287.Construction.both_rates
#print axioms Paper287.Construction.theorem_1_2
#check @Paper287.Construction.theorem_1_2

-- Counting
#print axioms Paper287.Counting.inside
#check @Paper287.Counting.inside
#print axioms Paper287.Counting.four_stage
#check @Paper287.Counting.four_stage
#print axioms Paper287.Counting.finite_bulk
#check @Paper287.Counting.finite_bulk
#print axioms Paper287.Counting.rates
#check @Paper287.Counting.rates

-- Descent
#print axioms Paper287.Descent.sum_grid
#check @Paper287.Descent.sum_grid
#print axioms Paper287.Descent.residual_grid
#check @Paper287.Descent.residual_grid
#print axioms Paper287.Descent.no_reuse
#check @Paper287.Descent.no_reuse
#print axioms Paper287.Descent.one_step
#check @Paper287.Descent.one_step
#print axioms Paper287.Descent.append
#check @Paper287.Descent.append
#print axioms Paper287.Descent.descend
#check @Paper287.Descent.descend
#print axioms Paper287.Descent.clear
#check @Paper287.Descent.clear
#print axioms Paper287.Descent.budget
#check @Paper287.Descent.budget

-- EvenReserve
#print axioms Paper287.EvenReserve.Valid.repr
#check @Paper287.EvenReserve.Valid.repr
#print axioms Paper287.EvenReserve.exact_sites
#check @Paper287.EvenReserve.exact_sites
#print axioms Paper287.EvenReserve.cap_sq
#check @Paper287.EvenReserve.cap_sq
#print axioms Paper287.EvenReserve.mass_bound
#check @Paper287.EvenReserve.mass_bound
#print axioms Paper287.EvenReserve.cheap
#check @Paper287.EvenReserve.cheap

-- Exceptional
#print axioms Paper287.Exceptional.large_square
#check @Paper287.Exceptional.large_square
#print axioms Paper287.Exceptional.density_bound
#check @Paper287.Exceptional.density_bound
#print axioms Paper287.Exceptional.sparse
#check @Paper287.Exceptional.sparse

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

-- Geometry
#print axioms Paper287.Geometry.positions
#check @Paper287.Geometry.positions

-- Incidence
#print axioms Paper287.Incidence.high
#check @Paper287.Incidence.high
#print axioms Paper287.Incidence.cardinal
#check @Paper287.Incidence.cardinal
#print axioms Paper287.Incidence.width
#check @Paper287.Incidence.width
#print axioms Paper287.Incidence.wide
#check @Paper287.Incidence.wide

-- Isolation
#print axioms Paper287.Isolation.frozen
#check @Paper287.Isolation.frozen
#print axioms Paper287.Isolation.interior
#check @Paper287.Isolation.interior
#print axioms Paper287.Isolation.separated
#check @Paper287.Isolation.separated
#print axioms Paper287.Isolation.size
#check @Paper287.Isolation.size
#print axioms Paper287.Isolation.from_mass
#check @Paper287.Isolation.from_mass
#print axioms Paper287.Isolation.sparse_freeze
#check @Paper287.Isolation.sparse_freeze
#print axioms Paper287.Isolation.grid_power
#check @Paper287.Isolation.grid_power
#print axioms Paper287.Isolation.exact_grid
#check @Paper287.Isolation.exact_grid

-- LargeTail
#print axioms Paper287.LargeTail.sparse
#check @Paper287.LargeTail.sparse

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

-- MajorArc
#print axioms Paper287.MajorArc.centered_parts
#check @Paper287.MajorArc.centered_parts
#print axioms Paper287.MajorArc.response_centered
#check @Paper287.MajorArc.response_centered
#print axioms Paper287.MajorArc.response_nonneg
#check @Paper287.MajorArc.response_nonneg
#print axioms Paper287.MajorArc.major
#check @Paper287.MajorArc.major
#print axioms Paper287.MajorArc.minorMajor
#check @Paper287.MajorArc.minorMajor

-- Manuscript
#print axioms Paper287.Manuscript.omitted_sub
#check @Paper287.Manuscript.omitted_sub
#print axioms Paper287.Manuscript.smooth_safe
#check @Paper287.Manuscript.smooth_safe
#print axioms Paper287.Manuscript.smooth_grid
#check @Paper287.Manuscript.smooth_grid
#print axioms Paper287.Manuscript.smooth_inside
#check @Paper287.Manuscript.smooth_inside
#print axioms Paper287.Manuscript.geometry
#check @Paper287.Manuscript.geometry
#print axioms Paper287.Manuscript.omitted_sparse
#check @Paper287.Manuscript.omitted_sparse

-- OddDense
#print axioms Paper287.OddDense.large
#check @Paper287.OddDense.large
#print axioms Paper287.OddDense.dense
#check @Paper287.OddDense.dense

-- Pools
#print axioms Paper287.Pools.unit_cofactor
#check @Paper287.Pools.unit_cofactor
#print axioms Paper287.Pools.full_site
#check @Paper287.Pools.full_site
#print axioms Paper287.Pools.cofactor
#check @Paper287.Pools.cofactor
#print axioms Paper287.Pools.phase_layer
#check @Paper287.Pools.phase_layer
#print axioms Paper287.Pools.long_layer
#check @Paper287.Pools.long_layer
#print axioms Paper287.Pools.odd_grid
#check @Paper287.Pools.odd_grid
#print axioms Paper287.Pools.binary
#check @Paper287.Pools.binary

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

-- PrimeBand
#print axioms Paper287.PrimeBand.grows
#check @Paper287.PrimeBand.grows
#print axioms Paper287.PrimeBand.cutoff_large
#check @Paper287.PrimeBand.cutoff_large
#print axioms Paper287.PrimeBand.ratio
#check @Paper287.PrimeBand.ratio
#print axioms Paper287.PrimeBand.diverges
#check @Paper287.PrimeBand.diverges

-- PrimeSupply
#print axioms Paper287.PrimeSupply.split_odd
#check @Paper287.PrimeSupply.split_odd
#print axioms Paper287.PrimeSupply.stage_one
#check @Paper287.PrimeSupply.stage_one
#print axioms Paper287.PrimeSupply.stage_two
#check @Paper287.PrimeSupply.stage_two
#print axioms Paper287.PrimeSupply.stage_three
#check @Paper287.PrimeSupply.stage_three
#print axioms Paper287.PrimeSupply.plan
#check @Paper287.PrimeSupply.plan
#print axioms Paper287.PrimeSupply.cofactor_dvd_belowLarge
#check @Paper287.PrimeSupply.cofactor_dvd_belowLarge

-- Quarter
#print axioms Paper287.quarter_asymptotic
#check @Paper287.quarter_asymptotic
#print axioms Paper287.exceptional_ratio
#check @Paper287.exceptional_ratio

-- Radius
#print axioms Paper287.Radius.at_floor
#check @Paper287.Radius.at_floor
#print axioms Paper287.Radius.eventual
#check @Paper287.Radius.eventual

-- Residues
#print axioms Paper287.Residues.mem_sums
#check @Paper287.Residues.mem_sums
#print axioms Paper287.Residues.zero_mem_sums
#check @Paper287.Residues.zero_mem_sums
#print axioms Paper287.Residues.card_sums
#check @Paper287.Residues.card_sums
#print axioms Paper287.Residues.cover
#check @Paper287.Residues.cover
#print axioms Paper287.Residues.cover_distinct_bounded
#check @Paper287.Residues.cover_distinct_bounded
#print axioms Paper287.Residues.cover_distinct
#check @Paper287.Residues.cover_distinct
#print axioms Paper287.Residues.cover_sqrt
#check @Paper287.Residues.cover_sqrt
#print axioms Paper287.Residues.inverses_inj
#check @Paper287.Residues.inverses_inj
#print axioms Paper287.Residues.cover_inverses
#check @Paper287.Residues.cover_inverses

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

-- Schedule
#print axioms Paper287.Schedule.block_power
#check @Paper287.Schedule.block_power
#print axioms Paper287.Schedule.small_power
#check @Paper287.Schedule.small_power
#print axioms Paper287.Schedule.cap_bound
#check @Paper287.Schedule.cap_bound
#print axioms Paper287.Schedule.universal
#check @Paper287.Schedule.universal
#print axioms Paper287.Schedule.cutoff
#check @Paper287.Schedule.cutoff
#print axioms Paper287.Schedule.initial
#check @Paper287.Schedule.initial

-- SmoothHit
#print axioms Paper287.SmoothHit.phase_character
#check @Paper287.SmoothHit.phase_character
#print axioms Paper287.SmoothHit.bernoulli_bound
#check @Paper287.SmoothHit.bernoulli_bound
#print axioms Paper287.SmoothHit.response_bound
#check @Paper287.SmoothHit.response_bound
#print axioms Paper287.SmoothHit.medium_energy
#check @Paper287.SmoothHit.medium_energy
#print axioms Paper287.SmoothHit.prob_lower
#check @Paper287.SmoothHit.prob_lower
#print axioms Paper287.SmoothHit.high_of_supply
#check @Paper287.SmoothHit.high_of_supply
#print axioms Paper287.SmoothHit.tail_bound
#check @Paper287.SmoothHit.tail_bound
#print axioms Paper287.SmoothHit.hit_of_positive
#check @Paper287.SmoothHit.hit_of_positive
#print axioms Paper287.SmoothHit.hits
#check @Paper287.SmoothHit.hits

-- SmoothSparse
#print axioms Paper287.SmoothSparse.variance
#check @Paper287.SmoothSparse.variance
#print axioms Paper287.SmoothSparse.sifted
#check @Paper287.SmoothSparse.sifted
#print axioms Paper287.SmoothSparse.mass_bound
#check @Paper287.SmoothSparse.mass_bound
#print axioms Paper287.SmoothSparse.shrink
#check @Paper287.SmoothSparse.shrink

-- StripSupply
#print axioms Paper287.StripSupply.strip_card
#check @Paper287.StripSupply.strip_card
#print axioms Paper287.StripSupply.strip_cost
#check @Paper287.StripSupply.strip_cost
#print axioms Paper287.StripSupply.cost
#check @Paper287.StripSupply.cost
#print axioms Paper287.StripSupply.supply
#check @Paper287.StripSupply.supply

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

-- TiltLimit
#print axioms Paper287.TiltLimit.bracket
#check @Paper287.TiltLimit.bracket
#print axioms Paper287.TiltLimit.eventual_bracket
#check @Paper287.TiltLimit.eventual_bracket
#print axioms Paper287.TiltLimit.eventual_unique
#check @Paper287.TiltLimit.eventual_unique
#print axioms Paper287.TiltLimit.tilt_tendsto
#check @Paper287.TiltLimit.tilt_tendsto
#print axioms Paper287.TiltLimit.exact_tilts
#check @Paper287.TiltLimit.exact_tilts
#print axioms Paper287.TiltLimit.paper_tilt
#check @Paper287.TiltLimit.paper_tilt
#print axioms Paper287.TiltLimit.cost_bound
#check @Paper287.TiltLimit.cost_bound
#print axioms Paper287.TiltLimit.target_tendsto
#check @Paper287.TiltLimit.target_tendsto
#print axioms Paper287.TiltLimit.reservoir_tilt
#check @Paper287.TiltLimit.reservoir_tilt
#print axioms Paper287.TiltLimit.density_deriv
#check @Paper287.TiltLimit.density_deriv
#print axioms Paper287.TiltLimit.slope_deriv
#check @Paper287.TiltLimit.slope_deriv
#print axioms Paper287.TiltLimit.limit_deriv
#check @Paper287.TiltLimit.limit_deriv
#print axioms Paper287.TiltLimit.limit_second
#check @Paper287.TiltLimit.limit_second
#print axioms Paper287.TiltLimit.entropy_bounds
#check @Paper287.TiltLimit.entropy_bounds
#print axioms Paper287.TiltLimit.entropy_deriv
#check @Paper287.TiltLimit.entropy_deriv
#print axioms Paper287.TiltLimit.limit_slope_strict
#check @Paper287.TiltLimit.limit_slope_strict
#print axioms Paper287.TiltLimit.limiting_tilt
#check @Paper287.TiltLimit.limiting_tilt
#print axioms Paper287.TiltLimit.strict_at_tilt
#check @Paper287.TiltLimit.strict_at_tilt
#print axioms Paper287.TiltLimit.entropy_minimizer
#check @Paper287.TiltLimit.entropy_minimizer
#print axioms Paper287.TiltLimit.entropy_pos
#check @Paper287.TiltLimit.entropy_pos
#print axioms Paper287.TiltLimit.reservoir_solution
#check @Paper287.TiltLimit.reservoir_solution
#print axioms Paper287.TiltLimit.pressure_deriv_limit
#check @Paper287.TiltLimit.pressure_deriv_limit
#print axioms Paper287.TiltLimit.weighted_implies_unweighted
#check @Paper287.TiltLimit.weighted_implies_unweighted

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

-- Variance
#print axioms Paper287.Variance.mean_erase_bound
#check @Paper287.Variance.mean_erase_bound
#print axioms Paper287.Variance.variance_step
#check @Paper287.Variance.variance_step
#print axioms Paper287.Variance.variance_le_sum
#check @Paper287.Variance.variance_le_sum
#print axioms Paper287.Variance.variance_bound
#check @Paper287.Variance.variance_bound
#print axioms Paper287.Variance.scaled_bound
#check @Paper287.Variance.scaled_bound
#print axioms Paper287.Variance.eventually_concentration
#check @Paper287.Variance.eventually_concentration
#print axioms Paper287.Variance.eventually_H80
#check @Paper287.Variance.eventually_H80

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
