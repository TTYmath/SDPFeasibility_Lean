import SmoothedSDP
import Lean.Util.CollectAxioms

/-!
Run with 'lake env lean Audit.lean' after 'lake build'. This is a dependency
check. Mathematical hypotheses in theorem statements are still hypotheses.
-/
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut allAxioms : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`SmoothedSDP).isPrefixOf mod do continue
    for name in data.constNames do
      let some ci := env.find? name | continue
      if ci.isAxiom then throwError "Added axiom {name}"
      unless ci.isTheorem do continue
      count := count + 1
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do throwError "Unexpected dependency {ax} in {name}"
        allAxioms := allAxioms.insert ax
  if count == 0 then throwError "No theorem declarations found"
  logInfo m!"Checked {count} theorem declarations including generated and private declarations."
  logInfo m!"Axiom dependencies: {allAxioms.toArray.qsort Name.lt}"

#print axioms SmoothedSDP.Example.constant_bits
#print axioms SmoothedSDP.Contact.simultaneous_primal
#print axioms SmoothedSDP.Contact.simultaneous_dual
#print axioms SmoothedSDP.Spectral.dual_gap
#print axioms SmoothedSDP.Grid.fixed_pair
#print axioms SmoothedSDP.Translation.record_bound
#print axioms SmoothedSDP.Translation.record_tail
#print axioms SmoothedSDP.Multi.candidates
#print axioms SmoothedSDP.Grid.split_grid_comparison
#print axioms SmoothedSDP.Grid.split_pencil
#print axioms SmoothedSDP.Grid.split_constraints_of_orthogonal
#print axioms SmoothedSDP.Roots.weighted_regular_finite
#print axioms SmoothedSDP.Roots.regular_value
#print axioms SmoothedSDP.Roots.critical_point
#print axioms SmoothedSDP.Multi.polynomial_compression
#print axioms SmoothedSDP.Multi.Process.induction_bound
#print axioms SmoothedSDP.Multi.lemma10
#print axioms SmoothedSDP.Multi.eventually_stage_size
#print axioms SmoothedSDP.Multi.external_rows_ae
#print axioms SmoothedSDP.Multi.uniform_integer_rows
#print axioms SmoothedSDP.Multi.Test.x_record
#print axioms SmoothedSDP.Multi.Test.y_record
#print axioms SmoothedSDP.Savings.y_net
#print axioms SmoothedSDP.Scales.pay_and_extrapay
#print axioms SmoothedSDP.primal_decision
#print axioms SmoothedSDP.dual_decision
#print axioms SmoothedSDP.cost_from_counts
#print axioms SmoothedSDP.Lattice.profile_isLeast
#print axioms SmoothedSDP.Lattice.lemma8_basis
#print axioms SmoothedSDP.Lattice.lemma8_kernel
#print axioms SmoothedSDP.Lattice.lemma9
#print axioms SmoothedSDP.Lattice.kernel_split_x
#print axioms SmoothedSDP.Lattice.kernel_split_y
#print axioms SmoothedSDP.Lattice.count_x
#print axioms SmoothedSDP.Lattice.classify
#print axioms SmoothedSDP.Lattice.FixedX.bound
#print axioms SmoothedSDP.Multi.approx_profile_integer_rows
#print axioms SmoothedSDP.Multi.y_first
#print axioms SmoothedSDP.Lattice.fixed_y_product
#print axioms SmoothedSDP.Lattice.Remaining.rows
#print axioms SmoothedSDP.ContactData.of_rational
#print axioms SmoothedSDP.cost_from_contacts
#print axioms SmoothedSDP.thresholds_exist
#print axioms SmoothedSDP.conditional_theorem1
#print axioms SmoothedSDP.Lattice.height_layer_sharp
#print axioms SmoothedSDP.Lattice.ShortModel.window
#print axioms SmoothedSDP.Lattice.label_box
#print axioms SmoothedSDP.Multi.sign_patterns
#print axioms SmoothedSDP.Multi.pivot_patterns
#print axioms SmoothedSDP.Lattice.adaptive_lists
#print axioms SmoothedSDP.Lattice.choose_shape
#print axioms SmoothedSDP.Lattice.lemma6
#print axioms SmoothedSDP.Lattice.lemma6_partition
#print axioms SmoothedSDP.Lattice.contact_catalogue
#print axioms SmoothedSDP.Lattice.shape_sum
#print axioms SmoothedSDP.Lattice.short_core
#print axioms SmoothedSDP.Lattice.matrix_case
#print axioms SmoothedSDP.Contact.Witness.matrix_complement_frobenius
#print axioms SmoothedSDP.Lattice.fresh_column
#print axioms SmoothedSDP.Lattice.pivot_ldl
#print axioms SmoothedSDP.Lattice.pivot_inverse
#print axioms SmoothedSDP.Lattice.inClass.lifted
#print axioms SmoothedSDP.Lattice.core_right_inverse
#print axioms SmoothedSDP.Lattice.KernelBasis.complete
#print axioms SmoothedSDP.Lattice.real_minor
#print axioms SmoothedSDP.Lattice.Completes.core_minor
#print axioms SmoothedSDP.Lattice.selected_cols
#print axioms SmoothedSDP.Lattice.finest_post
#print axioms SmoothedSDP.Lattice.BandErrors.coarsen
#print axioms SmoothedSDP.Lattice.secondDrawEvent.pivot_event
#print axioms SmoothedSDP.Lattice.ColumnTest.second
#print axioms SmoothedSDP.theorem1_from_tests
#print axioms SmoothedSDP.Lattice.equation41
#print axioms SmoothedSDP.Lattice.equation41_real
#print axioms SmoothedSDP.Lattice.saving_eq_secondSaving
#print axioms SmoothedSDP.Lattice.secondSaving_ge
#print axioms SmoothedSDP.Lattice.equation41_probability
#print axioms SmoothedSDP.Lattice.reverse_saving
#print axioms SmoothedSDP.Lattice.ldl_polynomial
#print axioms SmoothedSDP.Lattice.construct_model
#print axioms SmoothedSDP.Lattice.condition_columns
#print axioms SmoothedSDP.Lattice.box_description
#print axioms SmoothedSDP.Lattice.ColumnModel.describe
#print axioms SmoothedSDP.Lattice.ColumnModel.move
#print axioms SmoothedSDP.Lattice.ColumnModel.compact_hits
#print axioms SmoothedSDP.Lattice.ColumnModel.hit_bound
#print axioms SmoothedSDP.Lattice.pivot_event_bound
#print axioms SmoothedSDP.Lattice.column_test
#print axioms SmoothedSDP.matrix_row
#print axioms SmoothedSDP.proposition2_after41
#print axioms SmoothedSDP.theorem1_after41
#print axioms SmoothedSDP.psd_iff_coeff
#print axioms SmoothedSDP.dual_exact_system
#print axioms SmoothedSDP.PencilGrid.dual_iff
#print axioms SmoothedSDP.perturbed_real_size
#print axioms SmoothedSDP.gridSize_bounds
#print axioms SmoothedSDP.primal_faces
#print axioms SmoothedSDP.dual_faces
#print axioms SmoothedSDP.primal_face_max
#print axioms SmoothedSDP.dual_face_max
#print axioms SmoothedSDP.Schedule.answer_correct
#print axioms SmoothedSDP.Schedule.precision_stage
#print axioms SmoothedSDP.Schedule.mean_charge
#print axioms SmoothedSDP.theorem1_parallel
#print axioms SmoothedSDP.theorem1_encoded

#print axioms SmoothedSDP.Lattice.FixedXGain.sharp
#print axioms SmoothedSDP.Lattice.FixedXGain.weak
#print axioms SmoothedSDP.Lattice.fixed_x_product
#print axioms SmoothedSDP.Lattice.x_catalogue
#print axioms SmoothedSDP.Lattice.xContact.geometry
#print axioms SmoothedSDP.Lattice.XPivot.schur_tail_approx
#print axioms SmoothedSDP.Lattice.XPivot.tailY_error
#print axioms SmoothedSDP.Lattice.xContact.fresh_first
#print axioms SmoothedSDP.Lattice.xContact.fresh_row
#print axioms SmoothedSDP.Lattice.XShape.equation31
#print axioms SmoothedSDP.Lattice.XShape.equation32
#print axioms SmoothedSDP.Lattice.XShape.savings
#print axioms SmoothedSDP.Lattice.box_quadratic
#print axioms SmoothedSDP.Lattice.x_first_uniform
#print axioms SmoothedSDP.Lattice.x_second_uniform
#print axioms SmoothedSDP.Lattice.XShape.hitP_bound
#print axioms SmoothedSDP.Lattice.harmonic_polynomial
#print axioms SmoothedSDP.Lattice.XBasis.realize
#print axioms SmoothedSDP.Lattice.XBasis.hit_bound
#print axioms SmoothedSDP.Lattice.vector_first
#print axioms SmoothedSDP.Lattice.vector_second
#print axioms SmoothedSDP.Lattice.fixed_x_from_tests
#print axioms SmoothedSDP.fixed_vector_gain
#print axioms SmoothedSDP.fixed_vector
#print axioms SmoothedSDP.vector_equation33
#print axioms SmoothedSDP.vector_row
#print axioms SmoothedSDP.low_profile_sum
#print axioms SmoothedSDP.low_profile_tail
#print axioms SmoothedSDP.proposition2_residual
#print axioms SmoothedSDP.HighBound.two
#print axioms SmoothedSDP.proposition2_after_vector
#print axioms SmoothedSDP.theorem1_after_vector

#print axioms SmoothedSDP.Lattice.array_pair
#print axioms SmoothedSDP.Lattice.expandedGrid_bound
#print axioms SmoothedSDP.Translation.grid_retention
#print axioms SmoothedSDP.Translation.grid_of_shift
#print axioms SmoothedSDP.Translation.encodes_count
#print axioms SmoothedSDP.Translation.Cover.bound
#print axioms SmoothedSDP.Translation.Construction.cover
#print axioms SmoothedSDP.high_of_arrays
#print axioms SmoothedSDP.proposition2_from_arrays
#print axioms SmoothedSDP.theorem1_from_arrays

#print axioms SmoothedSDP.Translation.polar_alternative
#print axioms SmoothedSDP.Translation.slab_separate
#print axioms SmoothedSDP.Translation.slab_transfer
#print axioms SmoothedSDP.Translation.least_polar
#print axioms SmoothedSDP.Translation.least_span
#print axioms SmoothedSDP.Translation.Available.advance
#print axioms SmoothedSDP.Translation.Available.pivots
#print axioms SmoothedSDP.Translation.least_hit
#print axioms SmoothedSDP.Translation.select_oriented
#print axioms SmoothedSDP.Translation.round_translation
#print axioms SmoothedSDP.Translation.step_recover
#print axioms SmoothedSDP.Translation.recover_cell
#print axioms SmoothedSDP.Translation.boost_step
#print axioms SmoothedSDP.Translation.boost_oriented
#print axioms SmoothedSDP.Translation.boost_active
#print axioms SmoothedSDP.Translation.array_density
#print axioms SmoothedSDP.high_profile_half
#print axioms SmoothedSDP.high_profile
#print axioms SmoothedSDP.Thresholds.high
#print axioms SmoothedSDP.proposition2_at
#print axioms SmoothedSDP.proposition2
#print axioms SmoothedSDP.cost_of_lemma3
#print axioms SmoothedSDP.theorem1_after_probability
#print axioms SmoothedSDP.Schedule.Stages.Valid.iff
#print axioms SmoothedSDP.Schedule.race_first
#print axioms SmoothedSDP.Schedule.runAt_eq
#print axioms SmoothedSDP.preliminary_iff
#print axioms SmoothedSDP.preliminary_feasible
#print axioms SmoothedSDP.theorem1_of_routines
#print axioms SmoothedSDP.theorem1_uniform
#print axioms SmoothedSDP.dualSample_size
#print axioms SmoothedSDP.DualGrid.recover_det
#print axioms SmoothedSDP.DualGrid.dual_iff_integer
#print axioms SmoothedSDP.DualGrid.commonDen_size
#print axioms SmoothedSDP.DualGrid.recoveredInt_size_input
#print axioms SmoothedSDP.primal_system_iff
#print axioms SmoothedSDP.dual_system_iff
#print axioms SmoothedSDP.dual_system_size
#print axioms SmoothedSDP.primal_face_image
#print axioms SmoothedSDP.dual_face_image
#print axioms SmoothedSDP.primal_face_radii
#print axioms SmoothedSDP.dual_face_radii
#print axioms SmoothedSDP.faceD_grid
#print axioms SmoothedSDP.primal_slack_affine
#print axioms SmoothedSDP.dual_slack_affine
#print axioms SmoothedSDP.grid_slack_radii
#print axioms SmoothedSDP.grid_slack_log_ratio

#print axioms SmoothedSDP.primal_face_estimate
#print axioms SmoothedSDP.dual_face_estimate
#print axioms SmoothedSDP.Routines.Tests.valid
#print axioms SmoothedSDP.theorem1_of_tests

#print axioms SmoothedSDP.Binary.encode_unique_all
#print axioms SmoothedSDP.Binary.DenseInput.code_unique
#print axioms SmoothedSDP.Binary.short_probability
#print axioms SmoothedSDP.request_adequate
#print axioms SmoothedSDP.PK.primal_exact
#print axioms SmoothedSDP.PK.negative_iff
#print axioms SmoothedSDP.QE.readout_eq
#print axioms SmoothedSDP.QE.operation_count
#print axioms SmoothedSDP.QE.workspace
#print axioms SmoothedSDP.QE.dual_test
#print axioms SmoothedSDP.Weak.plane_eq_range
#print axioms SmoothedSDP.Weak.Oracle.primal
#print axioms SmoothedSDP.Weak.Oracle.dual
#print axioms SmoothedSDP.slackCertificate
#print axioms SmoothedSDP.Work.scan_spec
#print axioms SmoothedSDP.Work.exactWork_le_upper
#print axioms SmoothedSDP.lemma3
#print axioms SmoothedSDP.lemma3_grid
#print axioms SmoothedSDP.lemma3_full
#print axioms SmoothedSDP.theorem1_charged
#print axioms SmoothedSDP.theorem1_relative
#print axioms SmoothedSDP.theorem1_operations
#print axioms SmoothedSDP.theorem1_full
#print axioms SmoothedSDP.BitMachine.compose_some
#print axioms SmoothedSDP.BitMachine.compose_none
#print axioms SmoothedSDP.Implementation.run
#print axioms SmoothedSDP.theorem1_machine
#print axioms SmoothedSDP.theorem1

#print axioms SmoothedSDP.Tape.seq_runs
#print axioms SmoothedSDP.Tape.fork_runs
#print axioms SmoothedSDP.Tape.batch_runs
#print axioms SmoothedSDP.Tape.loop_runs
#print axioms SmoothedSDP.QE.interpolate_cramer
#print axioms SmoothedSDP.QE.readout_interpolate
#print axioms SmoothedSDP.Uniform.arithmeticOfDet
#print axioms SmoothedSDP.Uniform.Scalar.add
#print axioms SmoothedSDP.Uniform.Scalar.sub
#print axioms SmoothedSDP.Uniform.Scalar.mul
#print axioms SmoothedSDP.Uniform.Scalar.div
#print axioms SmoothedSDP.Uniform.Scalar.rat
#print axioms SmoothedSDP.Uniform.Words.sum
#print axioms SmoothedSDP.Uniform.Words.prod
#print axioms SmoothedSDP.Uniform.Words.inverse
#print axioms SmoothedSDP.Uniform.Words.denominator
#print axioms SmoothedSDP.Uniform.closure
#print axioms SmoothedSDP.Uniform.basicOfArithmetic
#print axioms SmoothedSDP.Uniform.listOps
#print axioms SmoothedSDP.Uniform.readOps
#print axioms SmoothedSDP.Uniform.dualOps
#print axioms SmoothedSDP.Uniform.Grid.grid
#print axioms SmoothedSDP.Uniform.Fast.tabulate
#print axioms SmoothedSDP.Uniform.parse_ready
#print axioms SmoothedSDP.Uniform.primalSlice_fast
#print axioms SmoothedSDP.Uniform.dualSlice_fast
#print axioms SmoothedSDP.Uniform.dualBuffer_fast
#print axioms SmoothedSDP.Uniform.WeakRoutine.run
#print axioms SmoothedSDP.Uniform.average_max
#print axioms SmoothedSDP.Uniform.finish_runs
#print axioms SmoothedSDP.Uniform.Published.front
#print axioms SmoothedSDP.Uniform.Published.primal
#print axioms SmoothedSDP.Uniform.Published.dual
#print axioms SmoothedSDP.Uniform.Published.front_machine
#print axioms SmoothedSDP.Uniform.Published.back_machine
#print axioms SmoothedSDP.Uniform.Published.implementation
#print axioms SmoothedSDP.Uniform.build_implementation
#print axioms SmoothedSDP.Responses.full
#print axioms SmoothedSDP.Uniform.build_approximation
#print axioms SmoothedSDP.lemma3_machine
#print axioms SmoothedSDP.lemma3_published
#print axioms SmoothedSDP.theorem1_published

#check SmoothedSDP.lemma3_published
#check SmoothedSDP.theorem1_published

#print axioms SmoothedSDP.Uniform.closure
#print axioms SmoothedSDP.Uniform.natOps
#print axioms SmoothedSDP.Uniform.Bits.add
#print axioms SmoothedSDP.Uniform.Bits.sub
#print axioms SmoothedSDP.Uniform.Bits.le
#print axioms SmoothedSDP.Uniform.Bits.mul
#print axioms SmoothedSDP.Uniform.Bits.quotient_remainder
#print axioms SmoothedSDP.Uniform.Bits.division_step
#print axioms SmoothedSDP.Uniform.Euclid.gcd
#print axioms SmoothedSDP.Uniform.Euclid.finished
#print axioms SmoothedSDP.Uniform.Euclid.shrink
#print axioms SmoothedSDP.Uniform.SignedParts.normalize
#print axioms SmoothedSDP.Uniform.arithmetic
#print axioms SmoothedSDP.Uniform.Rationals.add
#print axioms SmoothedSDP.Uniform.Rationals.sub
#print axioms SmoothedSDP.Uniform.Rationals.mul
#print axioms SmoothedSDP.Uniform.Rationals.div
#print axioms SmoothedSDP.Tape.loop_runs
#print axioms SmoothedSDP.Uniform.Fast.iterate
#print axioms SmoothedSDP.Uniform.Det.nextState
#print axioms SmoothedSDP.Uniform.Det.state_bound
#print axioms SmoothedSDP.FL.derivative_det
#print axioms SmoothedSDP.FL.coef_succ
#print axioms SmoothedSDP.FL.B_succ
#print axioms SmoothedSDP.FL.coef_bits
#print axioms SmoothedSDP.FL.B_bits
#print axioms SmoothedSDP.FL.bits_poly
#print axioms SmoothedSDP.FL.coef_last
#print axioms SmoothedSDP.Uniform.Det.compute
#print axioms SmoothedSDP.Uniform.Det.universal
#print axioms SmoothedSDP.rationalDet
#print axioms SmoothedSDP.FL.psd_iff
#print axioms SmoothedSDP.FL.cast_coef
#print axioms SmoothedSDP.psd_iff_coeff
#print axioms SmoothedSDP.Uniform.Det.coefficient
#print axioms SmoothedSDP.Uniform.Q.negCoefMax
#print axioms SmoothedSDP.Uniform.weakWordSize
#print axioms SmoothedSDP.Solver.output
#print axioms SmoothedSDP.Solver.specification
#print axioms SmoothedSDP.Solver.routine
#print axioms SmoothedSDP.Solver.faces
#print axioms SmoothedSDP.Tape.Runs.length_le
#print axioms SmoothedSDP.Uniform.WeakPrograms.approximate
#print axioms SmoothedSDP.Uniform.WeakRoutine.run
#print axioms SmoothedSDP.Solver.published
#print axioms SmoothedSDP.Solver.pkTime
#print axioms SmoothedSDP.Solver.qeTime
#print axioms SmoothedSDP.Uniform.quick_without_pk
#print axioms SmoothedSDP.Solver.oneSide
#print axioms SmoothedSDP.theorem1_single
#print axioms SmoothedSDP.single_run
#print axioms SmoothedSDP.Uniform.Published.front_machine
#print axioms SmoothedSDP.Uniform.Published.back_machine
#print axioms SmoothedSDP.BitMachine.Runs.first
#print axioms SmoothedSDP.theorem1_charged
#print axioms SmoothedSDP.oneRow_iff
#print axioms SmoothedSDP.one_row_machine
#print axioms SmoothedSDP.determinant_machine
#print axioms SmoothedSDP.psd_machine
#print axioms SmoothedSDP.theorem1_primal_one
#print axioms SmoothedSDP.lemma3_approximation
#print axioms SmoothedSDP.lemma3_exact_primal
#print axioms SmoothedSDP.lemma3_exact_dual
#print axioms SmoothedSDP.theorem1_primal
#print axioms SmoothedSDP.theorem1_dual
#print axioms SmoothedSDP.lemma3_machine_of_solvers
#print axioms SmoothedSDP.lemma3_of_solvers
#print axioms SmoothedSDP.theorem1_of_solvers

#print SmoothedSDP.PKMachine
#print SmoothedSDP.QEMachine
#print SmoothedSDP.WeakSDPMachine
#print SmoothedSDP.Solver.Correct
#print SmoothedSDP.SmoothedDecision
#print SmoothedSDP.ExactDecision

#check SmoothedSDP.rationalDet
#check SmoothedSDP.determinant_machine
#check SmoothedSDP.psd_machine
#check SmoothedSDP.theorem1_primal_one
#check SmoothedSDP.lemma3_approximation
#check SmoothedSDP.lemma3_exact_primal
#check SmoothedSDP.lemma3_exact_dual
#check SmoothedSDP.theorem1_primal
#check SmoothedSDP.theorem1_dual
#check SmoothedSDP.lemma3_machine_of_solvers
#check SmoothedSDP.lemma3_of_solvers
#check SmoothedSDP.theorem1_of_solvers

#print axioms SmoothedSDP.Uniform.Det.compute
#print axioms SmoothedSDP.Uniform.ReadyMatrix.inverse
#print axioms SmoothedSDP.Cut.exists_negative_rat
#print axioms SmoothedSDP.Cut.shift_gap
#print axioms SmoothedSDP.Cut.bad_false
#print axioms SmoothedSDP.Cut.normal_neg
#print axioms SmoothedSDP.Cut.cut_imp
#print axioms SmoothedSDP.Project.mul_proj
#print axioms SmoothedSDP.Project.proj_symm
#print axioms SmoothedSDP.Project.proj_fix
#print axioms SmoothedSDP.Uniform.ReadyMatrix.project
#print axioms SmoothedSDP.Weak.Slice.gram_kernel
#print axioms SmoothedSDP.Weak.Slice.point_dist
#print axioms SmoothedSDP.Weak.Slice.pullback_eval
#print axioms SmoothedSDP.Weak.Slice.good_ball
#print axioms SmoothedSDP.Uniform.slice_oracle
#print axioms SmoothedSDP.Uniform.pick_ready
#print axioms SmoothedSDP.Uniform.pick_spec
#print axioms SmoothedSDP.Weak.Slice.select_solves
#print axioms SmoothedSDP.Weak.Slice.solves
#print axioms SmoothedSDP.Uniform.slice_solve
#print axioms SmoothedSDP.Ellipsoid.round_error
#print axioms SmoothedSDP.Ellipsoid.round_size
#print axioms SmoothedSDP.Ellipsoid.scale_bound
#print axioms SmoothedSDP.Ellipsoid.step
#print axioms SmoothedSDP.Ellipsoid.advance
#print axioms SmoothedSDP.Ellipsoid.contract
#print axioms SmoothedSDP.Ellipsoid.volume
#print axioms SmoothedSDP.Ellipsoid.ball_det
#print axioms SmoothedSDP.Ellipsoid.covers
#print axioms SmoothedSDP.Ellipsoid.run_bounds
#print axioms SmoothedSDP.Ellipsoid.state_size
#print axioms SmoothedSDP.Ellipsoid.update_ready
#print axioms SmoothedSDP.Ellipsoid.record_length
#print axioms SmoothedSDP.Ellipsoid.center_ready
#print axioms SmoothedSDP.weak_machine
#print axioms SmoothedSDP.weak_optimization
#print axioms SmoothedSDP.lemma3_approx
#print axioms SmoothedSDP.lemma3_grid_approx
#print axioms SmoothedSDP.lemma3_machine_of_exact
#print axioms SmoothedSDP.lemma3_of_exact
#print axioms SmoothedSDP.theorem1_of_exact
#print axioms SmoothedSDP.theorem1_primal_of_pk
#print axioms SmoothedSDP.theorem1_dual_of_qe
#print axioms SmoothedSDP.partial_decision

#print SmoothedSDP.Weak.Slice.Valid
#print SmoothedSDP.Weak.Slice.Solves
#check SmoothedSDP.weak_machine
#check SmoothedSDP.weak_optimization
#check SmoothedSDP.lemma3_approx
#check SmoothedSDP.lemma3_grid_approx
#check SmoothedSDP.lemma3_machine_of_exact
#check SmoothedSDP.lemma3_of_exact
#check SmoothedSDP.theorem1_of_exact
#check SmoothedSDP.theorem1_primal_of_pk
#check SmoothedSDP.theorem1_dual_of_qe
#check SmoothedSDP.partial_decision

#print axioms SmoothedSDP.Multitape.simulate
#print axioms SmoothedSDP.Multitape.simulate_word
#print axioms SmoothedSDP.Multitape.transfer
#print axioms SmoothedSDP.weak_optimization_turing
#print axioms SmoothedSDP.lemma3_approx_turing
#print axioms SmoothedSDP.lemma3_turing
#print axioms SmoothedSDP.partial_decision_turing
#print axioms SmoothedSDP.theorem1_turing
#print axioms SmoothedSDP.theorem1_primal_turing
#print axioms SmoothedSDP.theorem1_dual_turing
#print axioms SmoothedSDP.lemma3_grid_approx_turing
#print axioms SmoothedSDP.theorem1_primal_one_turing

#print SmoothedSDP.Multitape.Machine
#print SmoothedSDP.Multitape.Exec
#check SmoothedSDP.weak_optimization_turing
#check SmoothedSDP.lemma3_approx_turing
#check SmoothedSDP.lemma3_turing
#check SmoothedSDP.partial_decision_turing
#check SmoothedSDP.theorem1_turing
#check SmoothedSDP.theorem1_primal_turing
#check SmoothedSDP.theorem1_dual_turing
#check SmoothedSDP.lemma3_grid_approx_turing
#check SmoothedSDP.theorem1_primal_one_turing


-- The exact algorithms used in the final results.
#print axioms SmoothedSDP.Exact.fixed_test
#print axioms SmoothedSDP.Exact.solution_bounds
#check SmoothedSDP.Exact.solution_bounds
#print axioms SmoothedSDP.Exact.primal_nonpos
#print axioms SmoothedSDP.Exact.dual_bound
#print axioms SmoothedSDP.Exact.good_iff
#print axioms SmoothedSDP.Exact.good_mono
#print axioms SmoothedSDP.Exact.boxVal_max
#print axioms SmoothedSDP.Exact.least_continuous
#print axioms SmoothedSDP.Exact.val_continuous
#print axioms SmoothedSDP.Exact.clear
#print axioms SmoothedSDP.Exact.barrier_degree
#print axioms SmoothedSDP.Exact.barrier_mass
#print axioms SmoothedSDP.Exact.entry_budget
#print axioms SmoothedSDP.Exact.barrier_budget
#print axioms SmoothedSDP.Exact.eval_barrier
#print axioms SmoothedSDP.Exact.barrier_root
#print axioms SmoothedSDP.Exact.box_root
#print axioms SmoothedSDP.Exact.tangency
#print axioms SmoothedSDP.Exact.tangency_gradient
#print axioms SmoothedSDP.Exact.first_limit
#print axioms SmoothedSDP.Exact.optimum_root
#print axioms SmoothedSDP.Exact.wDet
#print axioms SmoothedSDP.Exact.first_ne
#print axioms SmoothedSDP.Exact.first_le
#print axioms SmoothedSDP.Macaulay.Index_card_le
#print axioms SmoothedSDP.Macaulay.L_cases
#print axioms SmoothedSDP.Macaulay.T_cases
#print axioms SmoothedSDP.Macaulay.det_T_ne_zero
#print axioms SmoothedSDP.Macaulay.P_ne_zero
#print axioms SmoothedSDP.Macaulay.P_vanish
#print axioms SmoothedSDP.Macaulay.P_mass
#print axioms SmoothedSDP.Exact.relation
#print axioms SmoothedSDP.Exact.substT_lower
#print axioms SmoothedSDP.Exact.substTU_lower
#print axioms SmoothedSDP.Exact.stability
#print axioms SmoothedSDP.Exact.criterion
#print axioms SmoothedSDP.Exact.exponents
#print axioms SmoothedSDP.Exact.box_estimate
#print axioms SmoothedSDP.Exact.value_program
#print axioms SmoothedSDP.Exact.test_size_program
#print axioms SmoothedSDP.Exact.ready_verdict
#print axioms SmoothedSDP.Exact.verdict_correct
#print axioms SmoothedSDP.Exact.program
#print axioms SmoothedSDP.Exact.decision
#print axioms SmoothedSDP.exact_feasibility
#print axioms SmoothedSDP.lemma3_ordinary_verified
#print axioms SmoothedSDP.lemma3_verified
#print axioms SmoothedSDP.theorem1_binary
#print axioms SmoothedSDP.theorem1_verified
#print axioms SmoothedSDP.theorem1_primal_verified
#print axioms SmoothedSDP.theorem1_dual_verified
#print axioms SmoothedSDP.theorem1_paper
#print axioms SmoothedSDP.RuntimeTail.time_tail
#print axioms SmoothedSDP.theorem1_paper_with_tail

#print SmoothedSDP.Exact.Decision
#print SmoothedSDP.Exact.good
#print SmoothedSDP.Exact.testSize
#print SmoothedSDP.Exact.val
#print SmoothedSDP.Exact.verdict
#print SmoothedSDP.Sign.Primal
#print SmoothedSDP.Sign.Dual
#print SmoothedSDP.Sign.pencil
#print SmoothedSDP.Sign.constraints
#print SmoothedSDP.feasible
#print SmoothedSDP.Grid.Sample
#print SmoothedSDP.Perturbation
#print SmoothedSDP.perturbedRat
#print SmoothedSDP.denseSize
#print SmoothedSDP.gridSize
#print SmoothedSDP.mean
#print SmoothedSDP.Multitape.time

#check SmoothedSDP.Exact.decision
#check SmoothedSDP.exact_feasibility
#check SmoothedSDP.lemma3_ordinary_verified
#check SmoothedSDP.lemma3_verified
#check SmoothedSDP.theorem1_binary
#check SmoothedSDP.theorem1_verified
#check SmoothedSDP.theorem1_primal_verified
#check SmoothedSDP.theorem1_dual_verified
#check SmoothedSDP.theorem1_paper
#check SmoothedSDP.RuntimeTail.time_tail
#check SmoothedSDP.theorem1_paper_with_tail

-- Compare the actual conclusions in Lean. Removing the first two
-- binders from the version 11 statements must leave the version 12 types.
open Lean in
run_cmd do
  let env ← getEnv
  for (oldName,newName) in #[
      (`SmoothedSDP.theorem1_turing, `SmoothedSDP.theorem1_verified),
      (`SmoothedSDP.theorem1_of_exact, `SmoothedSDP.theorem1_binary)] do
    let some old := env.find? oldName | throwError "Missing reference theorem"
    let some fresh := env.find? newName | throwError "Missing current theorem"
    let .forallE _ (.const `SmoothedSDP.PKMachine _) rest _ := old.type
      | throwError "Expected primal hypothesis"
    let .forallE _ (.const `SmoothedSDP.QEMachine _) body _ := rest
      | throwError "Expected dual hypothesis"
    unless body == fresh.type do
      throwError "Changed conclusion of {oldName}"
    logInfo m!"Same conclusion after removing the two solver hypotheses: {newName}"

-- Traverse each proof independently, including its private declarations.
open Lean in
run_cmd do
  let env ← getEnv
  let solved := #[`SmoothedSDP.Exact.decision,
      `SmoothedSDP.exact_feasibility,
      `SmoothedSDP.lemma3_ordinary_verified,
      `SmoothedSDP.lemma3_verified,
      `SmoothedSDP.theorem1_binary,
      `SmoothedSDP.theorem1_verified,
      `SmoothedSDP.theorem1_primal_verified,
      `SmoothedSDP.theorem1_dual_verified,
      `SmoothedSDP.theorem1_paper, `SmoothedSDP.theorem1_paper_with_tail]
  let improved := solved ++ #[`SmoothedSDP.weak_optimization_turing,
      `SmoothedSDP.lemma3_approx_turing,
      `SmoothedSDP.lemma3_turing,
      `SmoothedSDP.partial_decision_turing,
      `SmoothedSDP.theorem1_turing,
      `SmoothedSDP.theorem1_primal_turing,
      `SmoothedSDP.theorem1_dual_turing,
      `SmoothedSDP.lemma3_grid_approx_turing] ++ #[`SmoothedSDP.weak_machine,
      `SmoothedSDP.weak_optimization,
      `SmoothedSDP.lemma3_approx,
      `SmoothedSDP.lemma3_grid_approx,
      `SmoothedSDP.lemma3_machine_of_exact,
      `SmoothedSDP.lemma3_of_exact,
      `SmoothedSDP.theorem1_of_exact,
      `SmoothedSDP.theorem1_primal_of_pk,
      `SmoothedSDP.theorem1_dual_of_qe,
      `SmoothedSDP.partial_decision]
  for root in improved ++ #[`SmoothedSDP.theorem1_primal_one_turing,
      `SmoothedSDP.proposition2,
      `SmoothedSDP.theorem1_of_tests,
      `SmoothedSDP.lemma3_full,
      `SmoothedSDP.theorem1_full,
      `SmoothedSDP.theorem1,
      `SmoothedSDP.lemma3_published,
      `SmoothedSDP.theorem1_published,
      `SmoothedSDP.rationalDet,
      `SmoothedSDP.determinant_machine,
      `SmoothedSDP.psd_machine,
      `SmoothedSDP.theorem1_primal_one,
      `SmoothedSDP.lemma3_approximation,
      `SmoothedSDP.lemma3_exact_primal,
      `SmoothedSDP.lemma3_exact_dual,
      `SmoothedSDP.theorem1_primal,
      `SmoothedSDP.theorem1_dual,
      `SmoothedSDP.lemma3_machine_of_solvers,
      `SmoothedSDP.lemma3_of_solvers,
      `SmoothedSDP.theorem1_of_solvers] do
    let mut stack := #[root]
    let mut visited : NameSet := {}
    for _ in [:100000] do
      if stack.isEmpty then break
      let n := stack.back!
      stack := stack.pop
      if visited.contains n then continue
      visited := visited.insert n
      let some ci := env.find? n | continue
      for c in ci.getUsedConstantsAsSet do
        if (`SmoothedSDP).isPrefixOf c || (`_private.SmoothedSDP).isPrefixOf c then
          stack := stack.push c
    if !stack.isEmpty then throwError "Increase recursion bound"
    let probability := #[`SmoothedSDP.Translation.polar_alternative,
    `SmoothedSDP.Translation.slab_separate,
    `SmoothedSDP.Translation.slab_transfer,
    `SmoothedSDP.Translation.least_polar,
    `SmoothedSDP.Translation.least_span,
    `SmoothedSDP.Translation.Available.advance,
    `SmoothedSDP.Translation.Available.pivots,
    `SmoothedSDP.Translation.least_hit,
    `SmoothedSDP.Translation.select_oriented,
    `SmoothedSDP.Translation.round_translation,
    `SmoothedSDP.Translation.step_recover,
    `SmoothedSDP.Translation.recover_cell,
    `SmoothedSDP.Translation.boost_step,
    `SmoothedSDP.Translation.boost_oriented,
    `SmoothedSDP.Translation.boost_active,
    `SmoothedSDP.Translation.array_density,
    `SmoothedSDP.Lattice.array_pair,
    `SmoothedSDP.Lattice.expandedGrid_bound,
    `SmoothedSDP.Translation.label_ratio,
    `SmoothedSDP.Translation.choose_shift,
    `SmoothedSDP.Translation.gridCenter_grid,
    `SmoothedSDP.Translation.Oriented.round,
    `SmoothedSDP.Translation.Boost.density_half,
    `SmoothedSDP.high_profile_half,
    `SmoothedSDP.high_profile,
    `SmoothedSDP.Thresholds.high,
    `SmoothedSDP.proposition2_at,
    `SmoothedSDP.proposition2_residual,
    `SmoothedSDP.low_profile_tail,
    `SmoothedSDP.Lattice.lemma6,`SmoothedSDP.Lattice.record_catalogue,
    `SmoothedSDP.Lattice.contact_catalogue,`SmoothedSDP.Lattice.pivot_ldl,
    `SmoothedSDP.Lattice.pivot_inverse,`SmoothedSDP.Lattice.real_minor,
    `SmoothedSDP.Lattice.Completes.core_minor,`SmoothedSDP.Lattice.finest_post,
    `SmoothedSDP.Lattice.fresh_column,`SmoothedSDP.Lattice.secondDrawEvent.pivot_event,
    `SmoothedSDP.Lattice.minor_union,`SmoothedSDP.Lattice.shape_sum,
    `SmoothedSDP.Lattice.ColumnTest.second,`SmoothedSDP.Lattice.short_core,
    `SmoothedSDP.Lattice.fixed_y_product,`SmoothedSDP.Multi.lemma10,
    `SmoothedSDP.Lattice.saving_eq_secondSaving,`SmoothedSDP.Lattice.secondSaving_ge,
    `SmoothedSDP.Lattice.reverse_saving,`SmoothedSDP.Lattice.pivot_event_bound,
    `SmoothedSDP.Lattice.condition_columns,`SmoothedSDP.Lattice.construct_model,
    `SmoothedSDP.Lattice.ColumnModel.describe,`SmoothedSDP.Lattice.ColumnModel.move,
    `SmoothedSDP.Lattice.ColumnModel.compact_hits,`SmoothedSDP.Lattice.column_test,
    `SmoothedSDP.fixed_vector_gain,`SmoothedSDP.Lattice.sum_x_rates,
    `SmoothedSDP.fixed_vector,`SmoothedSDP.Lattice.fixed_x_from_tests,
    `SmoothedSDP.Lattice.fixed_x_product,`SmoothedSDP.Lattice.x_catalogue,
    `SmoothedSDP.Lattice.XShape.savings,`SmoothedSDP.Lattice.xContact.geometry,
    `SmoothedSDP.Lattice.vector_first,`SmoothedSDP.Lattice.vector_second,
    `SmoothedSDP.Lattice.XPivot.schur_tail_approx,`SmoothedSDP.Lattice.XPivot.tailY_error,
    `SmoothedSDP.Lattice.xContact.fresh_first,`SmoothedSDP.Lattice.xContact.fresh_row,
    `SmoothedSDP.Lattice.box_quadratic,`SmoothedSDP.Lattice.harmonic_polynomial,
    `SmoothedSDP.Lattice.XBasis.realize,`SmoothedSDP.Lattice.XBasis.hit_bound,
    `SmoothedSDP.Lattice.x_first_uniform,`SmoothedSDP.Lattice.x_second_uniform,
    `SmoothedSDP.matrix_row]
    let scheduling := #[`SmoothedSDP.primal_face_estimate,
    `SmoothedSDP.dual_face_estimate,
    `SmoothedSDP.Routines.Tests.valid,
    `SmoothedSDP.theorem1_uniform,
    `SmoothedSDP.dual_system_iff,
    `SmoothedSDP.primal_system_iff,
    `SmoothedSDP.DualGrid.dual_iff_integer,
    `SmoothedSDP.primal_slack_iff,
    `SmoothedSDP.dual_slack_iff,
    `SmoothedSDP.proposition2,
    `SmoothedSDP.cost_of_lemma3,
    `SmoothedSDP.Schedule.mean_charge,
    `SmoothedSDP.Schedule.Stages.Valid.iff,
    `SmoothedSDP.Schedule.race_first,
    `SmoothedSDP.Schedule.runAt_eq,
    `SmoothedSDP.preliminary_iff,
    `SmoothedSDP.preliminary_feasible,
    `SmoothedSDP.theorem1_after_probability,
    `SmoothedSDP.theorem1_of_routines,
    `SmoothedSDP.gridSize_bounds,
    `SmoothedSDP.perturbed_denseSize,
    `SmoothedSDP.cancel_exact_factor]
    let algorithms := #[`SmoothedSDP.lemma3,
      `SmoothedSDP.Work.exact_spec,
      `SmoothedSDP.PK.primal_exact,
      `SmoothedSDP.QE.dual_test,
      `SmoothedSDP.QE.readout_eq,
      `SmoothedSDP.QE.operation_count,
      `SmoothedSDP.QE.preparation_bound,
      `SmoothedSDP.primal_system_iff,
      `SmoothedSDP.dual_system_iff,
      `SmoothedSDP.Work.approx_bound,
      `SmoothedSDP.Weak.Oracle.primal,
      `SmoothedSDP.Weak.Oracle.dual,
      `SmoothedSDP.Weak.Oracle.primal_length,
      `SmoothedSDP.Weak.Oracle.dual_length,
      `SmoothedSDP.Weak.plane_eq_range,
      `SmoothedSDP.Weak.Slice.Solves.approx,
      `SmoothedSDP.primalSlice_geometry,
      `SmoothedSDP.dualSlice_geometry,
      `SmoothedSDP.primal_face_estimate,
      `SmoothedSDP.dual_face_estimate,
      `SmoothedSDP.slackCertificate,
      `SmoothedSDP.maxWork_bound]
    let sequential := probability ++ algorithms ++ #[`SmoothedSDP.proposition2,
      `SmoothedSDP.Work.residual_tail,
      `SmoothedSDP.Work.fallback,
      `SmoothedSDP.request_adequate,
      `SmoothedSDP.size_from_realization,
      `SmoothedSDP.Binary.short_probability,
      `SmoothedSDP.Binary.encode_unique,
      `SmoothedSDP.PK.negative_iff,
      `SmoothedSDP.PK.quick_bound,
      `SmoothedSDP.Work.grid_correct,
      `SmoothedSDP.Work.phases,
      `SmoothedSDP.mean_from_tail,
      `SmoothedSDP.mean_two_events]
    let execution := #[`SmoothedSDP.Work.scan_spec,
      `SmoothedSDP.Work.front_spec,
      `SmoothedSDP.Work.back_spec]
    let preparation := #[`SmoothedSDP.preparation_certificates,
      `SmoothedSDP.QE.workspace,
      `SmoothedSDP.Responses.full]
    let uniform := #[`SmoothedSDP.Tape.seq_runs,
      `SmoothedSDP.Tape.fork_runs,
      `SmoothedSDP.Tape.batch_runs,
      `SmoothedSDP.Tape.loop_runs,
      `SmoothedSDP.QE.interpolate_cramer,
      `SmoothedSDP.QE.readout_interpolate,
      `SmoothedSDP.Uniform.arithmeticOfDet,
      `SmoothedSDP.Uniform.Scalar.add,
      `SmoothedSDP.Uniform.Scalar.sub,
      `SmoothedSDP.Uniform.Scalar.mul,
      `SmoothedSDP.Uniform.Scalar.div,
      `SmoothedSDP.Uniform.Scalar.rat,
      `SmoothedSDP.Uniform.Words.sum,
      `SmoothedSDP.Uniform.Words.prod,
      `SmoothedSDP.Uniform.Words.inverse,
      `SmoothedSDP.Uniform.Words.denominator,
      `SmoothedSDP.Uniform.closure,
      `SmoothedSDP.Uniform.basicOfArithmetic,
      `SmoothedSDP.Uniform.listOps,
      `SmoothedSDP.Uniform.readOps,
      `SmoothedSDP.Uniform.dualOps,
      `SmoothedSDP.Uniform.Grid.grid,
      `SmoothedSDP.Uniform.Fast.tabulate,
      `SmoothedSDP.Uniform.parse_ready,
      `SmoothedSDP.Uniform.primalSlice_fast,
      `SmoothedSDP.Uniform.dualSlice_fast,
      `SmoothedSDP.Uniform.dualBuffer_fast,
      `SmoothedSDP.Uniform.WeakRoutine.run,
      `SmoothedSDP.Uniform.average_max,
      `SmoothedSDP.Uniform.finish_runs,
      `SmoothedSDP.Uniform.Published.front,
      `SmoothedSDP.Uniform.Published.primal,
      `SmoothedSDP.Uniform.Published.dual,
      `SmoothedSDP.Uniform.Published.front_machine,
      `SmoothedSDP.Uniform.Published.back_machine,
      `SmoothedSDP.Uniform.Published.implementation,
      `SmoothedSDP.Uniform.build_implementation,
      `SmoothedSDP.Responses.full]
    let core := #[`SmoothedSDP.Uniform.closure,
      `SmoothedSDP.Uniform.natOps,
      `SmoothedSDP.Uniform.Bits.add,
      `SmoothedSDP.Uniform.Bits.sub,
      `SmoothedSDP.Uniform.Bits.le,
      `SmoothedSDP.Uniform.Bits.mul,
      `SmoothedSDP.Uniform.Bits.quotient_remainder,
      `SmoothedSDP.Uniform.Bits.division_step,
      `SmoothedSDP.Uniform.Euclid.gcd,
      `SmoothedSDP.Uniform.Euclid.finished,
      `SmoothedSDP.Uniform.Euclid.shrink,
      `SmoothedSDP.Uniform.SignedParts.normalize,
      `SmoothedSDP.Uniform.arithmetic,
      `SmoothedSDP.Uniform.Rationals.add,
      `SmoothedSDP.Uniform.Rationals.sub,
      `SmoothedSDP.Uniform.Rationals.mul,
      `SmoothedSDP.Uniform.Rationals.div,
      `SmoothedSDP.Tape.loop_runs,
      `SmoothedSDP.Uniform.Fast.iterate,
      `SmoothedSDP.Uniform.Det.nextState,
      `SmoothedSDP.Uniform.Det.state_bound,
      `SmoothedSDP.FL.derivative_det,
      `SmoothedSDP.FL.coef_succ,
      `SmoothedSDP.FL.B_succ,
      `SmoothedSDP.FL.coef_bits,
      `SmoothedSDP.FL.B_bits,
      `SmoothedSDP.FL.bits_poly]
    let determinant := core ++ #[`SmoothedSDP.FL.coef_last,
      `SmoothedSDP.Uniform.Det.compute,
      `SmoothedSDP.Uniform.Det.universal,
      `SmoothedSDP.rationalDet]
    let spectral := core ++ #[`SmoothedSDP.FL.psd_iff,
      `SmoothedSDP.FL.cast_coef,
      `SmoothedSDP.psd_iff_coeff,
      `SmoothedSDP.Uniform.Det.coefficient,
      `SmoothedSDP.Uniform.Q.negCoefMax]
    let weak := #[`SmoothedSDP.Uniform.weakWordSize,
      `SmoothedSDP.Solver.output,
      `SmoothedSDP.Solver.specification,
      `SmoothedSDP.Solver.routine,
      `SmoothedSDP.Solver.faces,
      `SmoothedSDP.Tape.Runs.length_le,
      `SmoothedSDP.Uniform.WeakPrograms.approximate,
      `SmoothedSDP.Uniform.WeakRoutine.run]
    let pair := determinant ++ spectral ++ weak ++ #[`SmoothedSDP.Solver.published,
      `SmoothedSDP.Solver.pkTime,
      `SmoothedSDP.Solver.qeTime,
      `SmoothedSDP.Uniform.quick_without_pk]
    let single := sequential ++ execution ++ determinant ++ spectral ++ weak ++ #[`SmoothedSDP.Solver.oneSide,
      `SmoothedSDP.theorem1_single,
      `SmoothedSDP.single_run,
      `SmoothedSDP.Uniform.Published.front_machine,
      `SmoothedSDP.Uniform.Published.back_machine,
      `SmoothedSDP.Uniform.quick_without_pk,
      `SmoothedSDP.BitMachine.Runs.first,
      `SmoothedSDP.theorem1_charged]

    let verifiedWeak := core ++ #[`SmoothedSDP.Uniform.Det.compute,
      `SmoothedSDP.Uniform.ReadyMatrix.inverse,
      `SmoothedSDP.Cut.exists_negative_rat,
      `SmoothedSDP.Cut.shift_gap,
      `SmoothedSDP.Cut.bad_false,
      `SmoothedSDP.Cut.normal_neg,
      `SmoothedSDP.Cut.cut_imp,
      `SmoothedSDP.Project.mul_proj,
      `SmoothedSDP.Project.proj_symm,
      `SmoothedSDP.Project.proj_fix,
      `SmoothedSDP.Uniform.ReadyMatrix.project,
      `SmoothedSDP.Weak.Slice.gram_kernel,
      `SmoothedSDP.Weak.Slice.point_dist,
      `SmoothedSDP.Weak.Slice.pullback_eval,
      `SmoothedSDP.Weak.Slice.good_ball,
      `SmoothedSDP.Uniform.slice_oracle,
      `SmoothedSDP.Uniform.pick_ready,
      `SmoothedSDP.Uniform.pick_spec,
      `SmoothedSDP.Weak.Slice.select_solves,
      `SmoothedSDP.Weak.Slice.solves,
      `SmoothedSDP.Uniform.slice_solve,
      `SmoothedSDP.Ellipsoid.round_error,
      `SmoothedSDP.Ellipsoid.round_size,
      `SmoothedSDP.Ellipsoid.scale_bound,
      `SmoothedSDP.Ellipsoid.step,
      `SmoothedSDP.Ellipsoid.advance,
      `SmoothedSDP.Ellipsoid.contract,
      `SmoothedSDP.Ellipsoid.volume,
      `SmoothedSDP.Ellipsoid.ball_det,
      `SmoothedSDP.Ellipsoid.covers,
      `SmoothedSDP.Ellipsoid.run_bounds,
      `SmoothedSDP.Ellipsoid.state_size,
      `SmoothedSDP.Ellipsoid.update_ready,
      `SmoothedSDP.Ellipsoid.record_length,
      `SmoothedSDP.Ellipsoid.center_ready,
      `SmoothedSDP.weak_machine]
    let exact := #[`SmoothedSDP.lemma3_turing,
      `SmoothedSDP.theorem1_turing] ++ #[`SmoothedSDP.lemma3_machine_of_exact,
      `SmoothedSDP.lemma3_of_exact,
      `SmoothedSDP.theorem1_of_exact]

    -- Check both the presence and the absence of each machine hypothesis.
    let both := #[`SmoothedSDP.lemma3_machine_of_solvers, `SmoothedSDP.lemma3_of_solvers,
      `SmoothedSDP.theorem1_of_solvers]
    let pk := root == `SmoothedSDP.theorem1_primal_turing || exact.contains root || root == `SmoothedSDP.theorem1_primal_of_pk ||
      both.contains root || root == `SmoothedSDP.theorem1_primal ||
      root == `SmoothedSDP.lemma3_exact_primal
    let qe := root == `SmoothedSDP.theorem1_dual_turing || exact.contains root || root == `SmoothedSDP.theorem1_dual_of_qe ||
      both.contains root || root == `SmoothedSDP.theorem1_dual ||
      root == `SmoothedSDP.lemma3_exact_dual
    let opt := improved.contains root || both.contains root || root == `SmoothedSDP.theorem1_primal ||
      root == `SmoothedSDP.theorem1_dual || root == `SmoothedSDP.lemma3_approximation
    for (contract,needed) in #[(`SmoothedSDP.PKMachine,pk), (`SmoothedSDP.QEMachine,qe),
        (`SmoothedSDP.WeakSDPMachine,opt)] do
      unless visited.contains contract == needed do
        throwError "Unexpected dependency status of {contract} for {root}"
    if pk || qe || opt || #[`SmoothedSDP.rationalDet, `SmoothedSDP.determinant_machine,
        `SmoothedSDP.psd_machine, `SmoothedSDP.theorem1_primal_one,
        `SmoothedSDP.theorem1_primal_one_turing, `SmoothedSDP.proposition2].contains root then
      -- Distinguish use of a proved contract in the proof from a free hypothesis.
      let some info := env.find? root | throwError "Unknown root {root}"
      let mut ty := info.type
      let mut args : NameSet := {}
      for _ in [:64] do
        let .forallE _ dom body _ := ty | break
        if let .const c _ := dom then args := args.insert c
        ty := body
      let weakArg := opt && !improved.contains root
      for (contract,needed) in #[ (`SmoothedSDP.PKMachine,pk), (`SmoothedSDP.QEMachine,qe),
          (`SmoothedSDP.WeakSDPMachine,weakArg)] do
        unless args.contains contract == needed do
          throwError "Unexpected solver argument {contract} for {root}"
      logInfo m!"Solver hypotheses of {root}   PK={pk} QE={qe} weak={weakArg}"
    if improved.contains root then
      for n in verifiedWeak do
        unless visited.contains n do throwError "Missing dependency {n} for {root}"
        logInfo m!"Used by {root}  {n}"
    if #[`SmoothedSDP.rationalDet, `SmoothedSDP.determinant_machine, `SmoothedSDP.psd_machine,
        `SmoothedSDP.theorem1_primal_one, `SmoothedSDP.weak_machine,
        `SmoothedSDP.weak_optimization].contains root then
      for forbidden in #[`SmoothedSDP.Uniform.arithmeticOfDet,`SmoothedSDP.PublishedSolvers,
          `SmoothedSDP.Responses,`SmoothedSDP.Uniform.Published] do
        if visited.contains forbidden then throwError "Unexpected {forbidden} in {root}"
    let turing := #[`SmoothedSDP.Multitape.compile, `SmoothedSDP.Multitape.change,
      `SmoothedSDP.Multitape.read, `SmoothedSDP.Multitape.initial, `SmoothedSDP.Multitape.Exec]
    let transfer := turing ++ #[`SmoothedSDP.Multitape.simulate,
      `SmoothedSDP.Multitape.transfer, `SmoothedSDP.Multitape.Runs.first]
    let direct := #[`SmoothedSDP.Exact.primal_nonpos,
      `SmoothedSDP.Exact.dual_bound,
      `SmoothedSDP.Exact.good_iff,
      `SmoothedSDP.Exact.good_mono,
      `SmoothedSDP.Exact.boxVal_max,
      `SmoothedSDP.Exact.least_continuous,
      `SmoothedSDP.Exact.val_continuous,
      `SmoothedSDP.Exact.clear,
      `SmoothedSDP.Exact.barrier_degree,
      `SmoothedSDP.Exact.barrier_mass,
      `SmoothedSDP.Exact.entry_budget,
      `SmoothedSDP.Exact.barrier_budget,
      `SmoothedSDP.Exact.eval_barrier,
      `SmoothedSDP.Exact.barrier_root,
      `SmoothedSDP.Exact.box_root,
      `SmoothedSDP.Exact.tangency,
      `SmoothedSDP.Exact.tangency_gradient,
      `SmoothedSDP.Exact.first_limit,
      `SmoothedSDP.Exact.optimum_root,
      `SmoothedSDP.Exact.wDet,
      `SmoothedSDP.Exact.first_ne,
      `SmoothedSDP.Exact.first_le,
      `SmoothedSDP.Macaulay.Index_card_le,
      `SmoothedSDP.Macaulay.L_cases,
      `SmoothedSDP.Macaulay.T_cases,
      `SmoothedSDP.Macaulay.det_T_ne_zero,
      `SmoothedSDP.Macaulay.P_ne_zero,
      `SmoothedSDP.Macaulay.P_vanish,
      `SmoothedSDP.Macaulay.P_mass,
      `SmoothedSDP.Exact.relation,
      `SmoothedSDP.Exact.substT_lower,
      `SmoothedSDP.Exact.substTU_lower,
      `SmoothedSDP.Exact.stability,
      `SmoothedSDP.Exact.criterion,
      `SmoothedSDP.Exact.exponents,
      `SmoothedSDP.Exact.box_estimate,
      `SmoothedSDP.Exact.value_program,
      `SmoothedSDP.Exact.test_size_program,
      `SmoothedSDP.Exact.ready_verdict,
      `SmoothedSDP.Exact.verdict_correct,
      `SmoothedSDP.Exact.program,
      `SmoothedSDP.Exact.decision]
    let pointwise := probability ++ #[`SmoothedSDP.proposition2, `SmoothedSDP.Work.residual_tail,
      `SmoothedSDP.Work.fallback, `SmoothedSDP.Binary.short_probability,
      `SmoothedSDP.Exact.Decision.machine, `SmoothedSDP.Exact.assemble_pointwise,
      `SmoothedSDP.Uniform.Published.front_machine, `SmoothedSDP.BitMachine.Runs.first,
      `SmoothedSDP.theorem1_charged, `SmoothedSDP.single_run]
    let final := pointwise ++ #[`SmoothedSDP.Exact.assemble, `SmoothedSDP.theorem1_binary]
    if solved.contains root then
      for n in direct do
        unless visited.contains n do throwError "Missing exact-decision dependency {n} for {root}"
        logInfo m!"Used by {root}  {n}"
      for n in #[`SmoothedSDP.PKMachine, `SmoothedSDP.QEMachine, `SmoothedSDP.PublishedSolvers,
          `SmoothedSDP.Solver.published, `SmoothedSDP.Solver.pkTime, `SmoothedSDP.Solver.qeTime,
          `SmoothedSDP.Uniform.Published.back_machine, `SmoothedSDP.theorem1_turing,
          `SmoothedSDP.theorem1_of_exact, `SmoothedSDP.lemma3_of_exact] do
        if visited.contains n then throwError "Unexpected external solver dependency {n} for {root}"
    let required :=
      if root == `SmoothedSDP.theorem1_paper || root == `SmoothedSDP.theorem1_paper_with_tail then
        pointwise ++ transfer ++ #[`SmoothedSDP.theorem1_paper_with_tail,
          `SmoothedSDP.RuntimeTail.time_tail, `SmoothedSDP.RuntimeTail.decay,
          `SmoothedSDP.Work.phases, `SmoothedSDP.Sign.Primal,
          `SmoothedSDP.Sign.Dual, `SmoothedSDP.perturbedRat, `SmoothedSDP.Binary.encode]
      else if root == `SmoothedSDP.theorem1_binary then final
      else if root == `SmoothedSDP.theorem1_verified ||
          root == `SmoothedSDP.theorem1_primal_verified || root == `SmoothedSDP.theorem1_dual_verified then
        final ++ transfer ++ #[`SmoothedSDP.theorem1_verified]
      else if root == `SmoothedSDP.lemma3_verified then
        turing ++ #[`SmoothedSDP.Multitape.simulate, `SmoothedSDP.Multitape.simulate_word,
          `SmoothedSDP.Exact.lemma3, `SmoothedSDP.lemma3_grid_approx]
      else if root == `SmoothedSDP.lemma3_ordinary_verified then
        #[`SmoothedSDP.Exact.lemma3_machine, `SmoothedSDP.lemma3_approx]
      else if root == `SmoothedSDP.exact_feasibility then
        turing ++ #[`SmoothedSDP.Multitape.simulate]
      else if root == `SmoothedSDP.Exact.decision then #[`SmoothedSDP.Exact.Decision]
      else if root == `SmoothedSDP.theorem1_turing then
        transfer ++ #[`SmoothedSDP.theorem1_of_exact, `SmoothedSDP.proposition2]
      else if root == `SmoothedSDP.theorem1_primal_turing then
        transfer ++ #[`SmoothedSDP.theorem1_primal_of_pk, `SmoothedSDP.turingDecision_of_smoothed]
      else if root == `SmoothedSDP.theorem1_dual_turing then
        transfer ++ #[`SmoothedSDP.theorem1_dual_of_qe, `SmoothedSDP.turingDecision_of_smoothed]
      else if root == `SmoothedSDP.lemma3_grid_approx_turing then
        turing ++ #[`SmoothedSDP.lemma3_grid_approx, `SmoothedSDP.Multitape.simulate_word]
      else if root == `SmoothedSDP.theorem1_primal_one_turing then
        transfer ++ #[`SmoothedSDP.theorem1_primal_one]
      else if root == `SmoothedSDP.partial_decision_turing then
        turing ++ #[`SmoothedSDP.partial_decision, `SmoothedSDP.Multitape.simulate,
          `SmoothedSDP.Multitape.undecided, `SmoothedSDP.Multitape.Runs.unique]
      else if root == `SmoothedSDP.weak_optimization_turing then
        turing ++ #[`SmoothedSDP.weak_optimization, `SmoothedSDP.Multitape.simulate_word]
      else if root == `SmoothedSDP.lemma3_approx_turing then
        turing ++ #[`SmoothedSDP.lemma3_approx, `SmoothedSDP.Multitape.simulate_word]
      else if root == `SmoothedSDP.lemma3_turing then
        turing ++ #[`SmoothedSDP.lemma3_of_exact, `SmoothedSDP.Multitape.simulate_word,
          `SmoothedSDP.Multitape.simulate]
      else if root == `SmoothedSDP.weak_machine || root == `SmoothedSDP.weak_optimization then
        #[`SmoothedSDP.Weak.Slice.Valid, `SmoothedSDP.Weak.Slice.Solves]
      else if root == `SmoothedSDP.partial_decision then
        probability ++ weak ++ #[`SmoothedSDP.proposition2, `SmoothedSDP.Work.residual_tail,
          `SmoothedSDP.Work.fallback, `SmoothedSDP.Work.correct, `SmoothedSDP.Binary.short_probability,
          `SmoothedSDP.undecided, `SmoothedSDP.Uniform.Published.front]
      else if root == `SmoothedSDP.lemma3_grid_approx then
        weak ++ determinant ++ #[`SmoothedSDP.lemma3_approx, `SmoothedSDP.Schedule.precision_stage,
          `SmoothedSDP.perturbed_denseSize, `SmoothedSDP.Uniform.build_approximation]
      else if root == `SmoothedSDP.rationalDet || root == `SmoothedSDP.determinant_machine then
        determinant
      else if root == `SmoothedSDP.psd_machine then spectral
      else if root == `SmoothedSDP.theorem1_primal_one then
        spectral ++ #[`SmoothedSDP.one_row_machine, `SmoothedSDP.oneRow_iff,
          `SmoothedSDP.Row.program, `SmoothedSDP.Row.correct,`SmoothedSDP.Uniform.parse_ready,
          `SmoothedSDP.BitMachine.Runs.first,`SmoothedSDP.perturbed_denseSize]
      else if root == `SmoothedSDP.lemma3_approximation ||
          root == `SmoothedSDP.lemma3_approx then
        weak ++ determinant ++ #[`SmoothedSDP.Uniform.build_approximation,
          `SmoothedSDP.Work.estimate_error]
      else if root == `SmoothedSDP.lemma3_exact_primal then
        #[`SmoothedSDP.Solver.pkTime,`SmoothedSDP.Uniform.Published.primal,
          `SmoothedSDP.primal_system_iff,`SmoothedSDP.Uniform.parse_ready]
      else if root == `SmoothedSDP.lemma3_exact_dual then
        determinant ++ #[`SmoothedSDP.Solver.qeTime,`SmoothedSDP.Uniform.Published.dual,
          `SmoothedSDP.dual_system_iff,`SmoothedSDP.Uniform.dualBuffer_fast]
      else if root == `SmoothedSDP.theorem1_primal ||
          root == `SmoothedSDP.theorem1_primal_of_pk then single ++ #[`SmoothedSDP.Solver.pkRoutine]
      else if root == `SmoothedSDP.theorem1_dual ||
          root == `SmoothedSDP.theorem1_dual_of_qe then single ++ #[`SmoothedSDP.Solver.qeRoutine]
      else if root == `SmoothedSDP.lemma3_machine_of_solvers ||
          root == `SmoothedSDP.lemma3_machine_of_exact then
        pair ++ algorithms ++ uniform ++ #[`SmoothedSDP.lemma3_machine]
      else if root == `SmoothedSDP.lemma3_of_solvers ||
          root == `SmoothedSDP.lemma3_of_exact then
        pair ++ algorithms ++ uniform ++ #[`SmoothedSDP.lemma3_published]
      else if root == `SmoothedSDP.theorem1_of_solvers ||
          root == `SmoothedSDP.theorem1_of_exact then
        pair ++ sequential ++ execution ++ uniform ++ #[`SmoothedSDP.theorem1_published,
          `SmoothedSDP.theorem1_machine,`SmoothedSDP.Implementation.run]
      else if root == `SmoothedSDP.proposition2 then probability
      else if root == `SmoothedSDP.theorem1_of_tests then probability ++ scheduling
      else if root == `SmoothedSDP.lemma3_full then
        algorithms ++ preparation ++ #[`SmoothedSDP.lemma3_grid, `SmoothedSDP.Work.back_spec]
      else if root == `SmoothedSDP.theorem1_full then
        sequential ++ execution ++ preparation ++ #[`SmoothedSDP.theorem1_charged,
      `SmoothedSDP.theorem1_relative,
      `SmoothedSDP.theorem1_operations,
      `SmoothedSDP.Work.execute_spec]
      else if root == `SmoothedSDP.lemma3_published then
        algorithms ++ uniform ++ #[`SmoothedSDP.Uniform.build_approximation, `SmoothedSDP.lemma3_machine]
      else sequential ++ execution ++ (if root == `SmoothedSDP.theorem1_published then
        uniform ++ #[`SmoothedSDP.theorem1] else #[]) ++ #[`SmoothedSDP.theorem1_charged,
      `SmoothedSDP.BitMachine.compose_some,
      `SmoothedSDP.BitMachine.compose_none,
      `SmoothedSDP.BitMachine.Runs.first,
      `SmoothedSDP.Implementation.run,
      `SmoothedSDP.theorem1_machine]
    for n in required do
      unless visited.contains n do throwError "Missing dependency {n} for {root}"
      logInfo m!"Used by {root}  {n}"
