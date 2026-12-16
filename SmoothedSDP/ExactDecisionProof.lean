import SmoothedSDP.ExactEvaluation
import SmoothedSDP.ExactBarrierMass
import SmoothedSDP.MacaulayMass
import SmoothedSDP.ExactCriterion
import SmoothedSDP.ExactProgram

/-!
# Exact feasibility without an assumed algebraic solver

The bivariate polynomial controls the decision precision in the proof.
The machine itself computes a dyadic scale and a single weak optimum.
-/
noncomputable section
namespace SmoothedSDP.Exact
open Uniform

/-- A nonzero integral polynomial of bounded weighted coefficient sum
vanishes on the entire graph of the optimum for the selected pencil. -/
theorem relation (dual : Bool) (a : Instance) (hdim : a.m < a.n * (a.n + 1) / 2) :
    ∃ P : Duo, P ≠ 0 ∧ Mass.w P ≤ 2 ^ ((a.n ^ a.m * a.size) ^ 100) ∧
      ∀ t, substTU t (val (a.A.map (Rat.cast : ℚ → ℝ)) (fun i => (a.b i : ℝ))
        (realTuple a.X) dual t) P = 0 := by
  obtain ⟨d,hd,hd',hA,hb,hY⟩ := clear a.A a.b a.X
  let H := barrier a.A a.b a.X dual d
  let D := cutoff a.n a.m
  refine ⟨firstPart (Macaulay.P D H), first_ne (Macaulay.P_ne_zero _ _), ?_, ?_⟩
  · obtain ⟨_,hnM,hmM⟩ := dense_dims a.A a.b a.X (NeZero.pos a.n) a.hm
    refine (first_le _).trans (Macaulay.P_mass a.hn a.hm hdim hnM hmM H
      (barrier_degree _ _ _ _ _) ?_)
    exact barrier_mass _ _ _ _ _ a.hn hnM hmM hd' (fun i j => (hA i j).2)
      (fun i => (hb i).2) (fun l i j => (hY l i j).2)
  · exact barrier_root a.A a.b a.X dual d (fun i j => (hA i j).1)
      (fun i => (hb i).1) (fun l i j => (hY l i j).1) hd a.h₀ a.hX

/-- One uniform binary decision algorithm for each side in the range
of Theorem 1. There is no assumption on the size of the perturbation. -/
theorem decision (dual : Bool) : Decision dual := by
  apply program dual 103 210
  intro a hdim
  obtain ⟨P,hP,hw,he⟩ := relation dual a hdim
  exact criterion dual a hP hw he

end SmoothedSDP.Exact
