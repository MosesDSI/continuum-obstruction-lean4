import ContinuumObstruction.DiscreteResolution

/-!
  RefereeCheck.lean — Standalone zero-custom-tool verification for independent reviewers.
  Uses ONLY stock Lean 4 (`#check` and `#print axioms`) — no `#eval`, no Python, no scripts.
  Run: `lake env lean --trust=0 RefereeCheck.lean`
  Expected: every theorem below reports "does not depend on any axioms".
-/

#check @ContinuumObstruction.cauchy_trichotomy_implies_LPO
#print axioms ContinuumObstruction.cauchy_trichotomy_implies_LPO

#check @ContinuumObstruction.cauchy_order_decidable_implies_LPO
#print axioms ContinuumObstruction.cauchy_order_decidable_implies_LPO

#check @ContinuumObstruction.cauchy_le_total_implies_LLPO
#print axioms ContinuumObstruction.cauchy_le_total_implies_LLPO

#check @ContinuumObstruction.ivt_implies_LLPO
#print axioms ContinuumObstruction.ivt_implies_LLPO

#check @ContinuumObstruction.lub_completeness_implies_WLPO
#print axioms ContinuumObstruction.lub_completeness_implies_WLPO

#check @ContinuumObstruction.rational_measurement_gap
#print axioms ContinuumObstruction.rational_measurement_gap

#check @ContinuumObstruction.field_cut_open
#print axioms ContinuumObstruction.field_cut_open

#check @ContinuumObstruction.qext_cut_resolved
#print axioms ContinuumObstruction.qext_cut_resolved

#check @ContinuumObstruction.qext_second_cut_still_open
#print axioms ContinuumObstruction.qext_second_cut_still_open

#check @ContinuumObstruction.extPair_norm_mul
#print axioms ContinuumObstruction.extPair_norm_mul

#check @ContinuumObstruction.pell_contraction_conserves_norm
#print axioms ContinuumObstruction.pell_contraction_conserves_norm

#check @ContinuumObstruction.pell_30_contraction_conserves_norm
#print axioms ContinuumObstruction.pell_30_contraction_conserves_norm

#check @ContinuumObstruction.pell_33_contraction_conserves_norm
#print axioms ContinuumObstruction.pell_33_contraction_conserves_norm

#check @ContinuumObstruction.pell_110_contraction_conserves_norm
#print axioms ContinuumObstruction.pell_110_contraction_conserves_norm

#check @ContinuumObstruction.pell_2_contraction_conserves_norm
#print axioms ContinuumObstruction.pell_2_contraction_conserves_norm

#check @ContinuumObstruction.continuum_obstruction_vs_discrete_resolution
#print axioms ContinuumObstruction.continuum_obstruction_vs_discrete_resolution
