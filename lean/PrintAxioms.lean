-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations.Paper.Statements
public import HardSphereFluctuations.Paper.KineticTheorem
public import HardSphereFluctuations.Paper.BackgroundTheorem
public import HardSphereFluctuations.Paper.VolumeTheorem
public import HardSphereFluctuations.Paper.FluctuationTheorem
public import HardSphereFluctuations.Paper.EnergyComplete
public import HardSphereFluctuations.Paper.BulkTheorems
public import HardSphereFluctuations.Paper.FluidLimit

-- Theorem 2.1
#check @HardSphereFluctuations.kinetic_process_limit
#print axioms HardSphereFluctuations.kinetic_process_limit
-- Lemma 2.2
#check @HardSphereFluctuations.marked_cumulant_bounds
#print axioms HardSphereFluctuations.marked_cumulant_bounds
-- Lemma 3.1
#check @HardSphereFluctuations.concrete_collision_operator_system_realization_unconditional
#print axioms HardSphereFluctuations.concrete_collision_operator_system_realization_unconditional
#check @HardSphereFluctuations.collision_freq_comparable
#print axioms HardSphereFluctuations.collision_freq_comparable
#check @HardSphereFluctuations.concrete_unbounded_L_self_adjoint
#print axioms HardSphereFluctuations.concrete_unbounded_L_self_adjoint
#check @HardSphereFluctuations.carleman_pointwise_and_dirichlet_form_identity
#print axioms HardSphereFluctuations.carleman_pointwise_and_dirichlet_form_identity
-- Theorem 4.1
#check @HardSphereFluctuations.background_theorem
#print axioms HardSphereFluctuations.background_theorem
-- Proposition 5.1
#check @HardSphereFluctuations.volume_limit
#print axioms HardSphereFluctuations.volume_limit
-- Theorem 6.1
#check @HardSphereFluctuations.fluctuation_convergence
#print axioms HardSphereFluctuations.fluctuation_convergence
#check @HardSphereFluctuations.fluctuation_convergence_tests
#print axioms HardSphereFluctuations.fluctuation_convergence_tests
#check @HardSphereFluctuations.fluctuation_coupling_rate
#print axioms HardSphereFluctuations.fluctuation_coupling_rate
-- Lemma 6.2
#check @HardSphereFluctuations.two_weight_energy
#print axioms HardSphereFluctuations.two_weight_energy
-- Theorem 7.1
#check @HardSphereFluctuations.bulk_transient_limit
#print axioms HardSphereFluctuations.bulk_transient_limit
#check @HardSphereFluctuations.bulk_stationary_limit
#print axioms HardSphereFluctuations.bulk_stationary_limit
#check @HardSphereFluctuations.bulk_diagonal_limit
#print axioms HardSphereFluctuations.bulk_diagonal_limit
#check @HardSphereFluctuations.bulk_stationary_densities
#print axioms HardSphereFluctuations.bulk_stationary_densities
-- Corollary 7.2
#check @HardSphereFluctuations.bulk_variance_growth
#print axioms HardSphereFluctuations.bulk_variance_growth
#check @HardSphereFluctuations.bulk_parabolic_limit
#print axioms HardSphereFluctuations.bulk_parabolic_limit

-- Proposition 5.1 and Theorem 6.1, one after the other
#check @HardSphereFluctuations.particles_to_fluid
#print axioms HardSphereFluctuations.particles_to_fluid
