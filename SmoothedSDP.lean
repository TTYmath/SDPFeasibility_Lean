import SmoothedSDP.AlgorithmicTests
import SmoothedSDP.AppendixC
import SmoothedSDP.ClassPartition
import SmoothedSDP.ExactRadius
import SmoothedSDP.Example
import SmoothedSDP.External
import SmoothedSDP.PaperTheorem
import SmoothedSDP.Records
import SmoothedSDP.StageSize
import SmoothedSDP.UniqueEncoding
import SmoothedSDP.VectorSavings

/-!
# Smoothed SDP feasibility under partial bit randomization

SmoothedSDP.theorem1_paper_with_tail proves exact correctness on every
draw for both deterministic multitape machines. One polynomial bounds
the expected first halting time and is the threshold in the tail bound.
SmoothedSDP.lemma3_verified proves both algorithmic bounds
in the dimensions of Theorem 1. Neither theorem has solver hypotheses.

SmoothedSDP.proposition2 gives both probability estimates.
SmoothedSDP.exact_feasibility supplies the worst-case exact decisions.
SmoothedSDP.theorem1_paper retains the earlier mean-time statement.
SmoothedSDP.Exact.solution_bounds gives explicit size bounds for solutions.
See README.md and ExactDecision.md for the statements and proof.
-/
