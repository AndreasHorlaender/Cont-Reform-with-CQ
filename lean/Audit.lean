import ContinuousReformulation
import Lean.Util.CollectAxioms

/-! Run with `lake env lean Audit.lean` after `lake build`.
Every project theorem is checked for its transitive axiom dependencies.
The audit rejects placeholders and any axioms beyond Lean's usual classical
logic, propositional extensionality, and quotient soundness.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if "ContinuousReformulation".isPrefixOf name.toString then
      match info with
      | .axiomInfo _ => throwError "Project axiom is forbidden: {name}"
      | .thmInfo _ =>
        count := count + 1
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Unapproved axiom {ax} in {name}"
      | _ => pure ()
  logInfo m!"Axiom audit passed for {count} project theorems."

#print axioms ContinuousReformulation.Problem.licq_of_clicq
#print axioms ContinuousReformulation.Problem.mfcq_of_cmfcq
#print axioms ContinuousReformulation.Problem.acq_of_cacq
#print axioms ContinuousReformulation.Problem.kkt
#print axioms ContinuousReformulation.Problem.kkt_iff_exists_reformulatedKKT
#print axioms ContinuousReformulation.NLP.kkt
#print axioms ContinuousReformulation.Problem.excluded_assignment
#print axioms ContinuousReformulation.Problem.kkt_iff_subproblem
#print axioms ContinuousReformulation.Problem.mpcc_not_licq
#print axioms ContinuousReformulation.Problem.mpcc_not_mfcq
#print axioms ContinuousReformulation.Problem.cacq_addConstraints_iff
#print axioms ContinuousReformulation.Problem.clicq_addInequalities_iff
#print axioms ContinuousReformulation.Problem.cmfcq_addInequalities_iff
#print axioms ContinuousReformulation.GDP.feasible_iff_exists_slacks
#print axioms ContinuousReformulation.GDPRef.Data.ref_feasible_iff
#print axioms ContinuousReformulation.GDPRef.Data.licq
#print axioms ContinuousReformulation.GDPRef.Data.mfcq
#print axioms ContinuousReformulation.GDPRef.Data.acq
#print axioms ContinuousReformulation.SlackExtension.licq_preserved
#print axioms ContinuousReformulation.SlackExtension.mfcq_preserved
#print axioms ContinuousReformulation.SlackExtension.acq_preserved
#print axioms ContinuousReformulation.bounded_int_binary_encoding
#print axioms ContinuousReformulation.integer_interval_iff_encoding
#print axioms ContinuousReformulation.exists_encoding_above_upper
#print axioms ContinuousReformulation.relaxed_bound_inactive
#print axioms ContinuousReformulation.IntProblem.encoded_feasible_iff
#print axioms ContinuousReformulation.IntProblem.kkt
#print axioms ContinuousReformulation.posTangentConeAt_eq_paper
#print axioms ContinuousReformulation.Problem.cacq_iff_paper
#print axioms ContinuousReformulation.Problem.acq_iff_paper
