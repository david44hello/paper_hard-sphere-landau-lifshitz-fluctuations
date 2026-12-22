-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardSphereFluctuations

/-!
The library proves the compared theorems under the names used in `RegistryChallenge.lean`:

* `HardSphereFluctuations/Paper/FluidLimit.lean`: `particles_to_fluid`, `rest_isStrongFluidSolution`, `rest_fluidCov`
* `HardSphereFluctuations/Paper/BulkTheorems.lean`: `bulk_transient_limit`, `bulk_variance_growth`
* `HardSphereFluctuations/Paper/BackgroundTheorem.lean`: `hard_sphere_coefficients`

Their definitions are in `HardSphereFluctuations/Defs/`. The import is public, because the theorems must be visible through
this file. The file declares nothing itself.
-/
