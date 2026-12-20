# Kernel axiom audit

Lean reported dependencies for 32 distinct declarations in 32 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `HardSphereFluctuations.affine_time_shift_invariance` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.background_bootstrap_closure` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bg_thm` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bracket_eq_two_dirichlet_and_equilibrium_intensities` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_angular_and_wavelength_scaling` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_dynamic_to_static_integral` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_equal_time_double_integral` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_growth` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_main_diagonal` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_main_stationary` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.bulk_main_transient` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.coupling_lower_bound_core` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.dhm_v4_connection_count_threshold` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.dhm_v4_gaussian_exponent_allocation` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.discrepancy_centering_decay` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.elastic_collision_invariants` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.flu_energy` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.flu_main_convergence` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.flu_main_coupling_rate` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.fourth_moment_regime_bound` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.gaussian_moments_exact` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.hermite_series_summable` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.interfaces_nonvacuous` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.invariant_flux_convection_identity` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.kin_main` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.kin_mark` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.op_lem` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.pair_speed_sum_bound` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.second_order_datum_positivity_and_collision_cancel` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.sqrt_density_comparison_and_increment_matching` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.vol_prop` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `HardSphereFluctuations.volume_rescaling_identities` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
