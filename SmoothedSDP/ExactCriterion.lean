import SmoothedSDP.ExactGeometry
import SmoothedSDP.ExactStability
import SmoothedSDP.ExactBudget
import SmoothedSDP.UniformInstance

/-! The fixed dyadic test and its separation bound for either feasibility problem. -/
noncomputable section
namespace SmoothedSDP.Exact
open Uniform

theorem criterion (dual : Bool) (a : Instance) {P : Duo} (hP : P ≠ 0)
    (hw : Mass.w P ≤ 2 ^ ((a.n ^ a.m * a.size) ^ 100))
    (hroot : ∀ t, substTU t (val (a.A.map (Rat.cast : ℚ → ℝ))
      (fun i => (a.b i : ℝ)) (realTuple a.X) dual t) P = 0) :
    let t := tiny (testSize a.n a.m a.size 103)
    let z := val (a.A.map (Rat.cast : ℚ → ℝ)) (fun i => (a.b i : ℝ)) (realTuple a.X) dual t
    (feasible (realTuple a.X) (a.A.map (Rat.cast : ℚ → ℝ))
      (fun i => (a.b i : ℝ)) dual ↔ good dual z) ∧
    (z ≠ 0 → (tiny (testSize a.n a.m a.size 210) : ℝ) ≤ |z|) := by
  let b : Fin a.m → ℝ := fun i => (a.b i : ℝ)
  have hx := exponents (m := a.m) a.hn a.size_ge
  obtain ⟨hgap,hs⟩ := stability hP hw (val_continuous a.h₀ b a.hX dual) hroot hx.1 hx.2 dual
  refine ⟨(good_iff a.h₀ b a.hX dual).trans ⟨?_, ?_⟩, hgap⟩
  · rintro ⟨s,hpos,h⟩
    rcases le_total s (tiny (testSize a.n a.m a.size 103) : ℝ) with hst | hts
    · exact hs s hpos hst h
    · exact good_mono a.h₀ b a.hX dual (tiny_pos _) hts h
  · intro h
    exact ⟨_,tiny_pos _,h⟩

end SmoothedSDP.Exact
