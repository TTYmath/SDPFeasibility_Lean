import Correspondence
import Boundary
import Lean.Util.CollectAxioms

/-!
# Reproducible checks for the correspondence audit

Run ./audit/verify.sh from the project root after lake build.
The independent definitions are in Statement, TapeModel and CodeModel.
-/
open Fidelity

#print Fidelity.Manuscript
#print Fidelity.guarantee
#print Fidelity.First
#print Fidelity.psd
#print Fidelity.primal
#print Fidelity.dual
#check SmoothedSDP.theorem1_paper_with_tail
#check Fidelity.code_unique
#check Fidelity.grid_independent
#check Fidelity.run_iff
#check Fidelity.first_iff
#check Fidelity.same_slow_count
#check Fidelity.guarantee_iff
#check Fidelity.manuscript_verified
#check Fidelity.every_input Fidelity.manuscript_verified
#check Fidelity.four_answers
#check Fidelity.Boundary.arbitrarily_close
#check Fidelity.Boundary.forced_rejection Fidelity.manuscript_verified
#print axioms SmoothedSDP.theorem1_paper_with_tail
#print axioms Fidelity.manuscript_verified
#print axioms Fidelity.Boundary.forced_rejection

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let auditModules := #[`CodeModel, `TapeModel, `Statement, `Cylinder, `GridAudit, `Semidefinite, `Coverage, `Boundary, `CodeBridge, `TapeBridge, `Correspondence]
  let mut n := 0
  let mut checked := 0
  let mut axs : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless auditModules.contains mod do continue
    checked := checked + 1
    for name in data.constNames do
      let some ci := env.find? name | throwError "Missing declaration {name}"
      if ci.isAxiom then throwError "Unexpected axiom {name}"
      unless ci.isTheorem do continue
      n := n + 1
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "Unexpected {ax} in {name}"
        axs := axs.insert ax
  unless checked == auditModules.size && n > 0 do throwError "Incomplete audit"
  logInfo m!"Checked {n} theorem declarations from {checked} additional audit modules."
  logInfo m!"Audit axiom dependencies: {axs.toArray.qsort Name.lt}"
