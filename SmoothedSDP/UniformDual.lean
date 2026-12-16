import SmoothedSDP.UniformDualSamples

/-!
# Uniform dual coefficient construction

The determinant samples and the Cramer matrices are assembled by indexed
rational arithmetic. The input-dependent grid size is a bound for the
enumerator, never an argument specifying which samples or coefficients
to compute.
-/

namespace SmoothedSDP.Uniform
open Tape QE Matrix

variable {α : Type} {c : Ctx α} [Basic] [Closure]
  {n m : α → ℕ}

theorem Q.interpolationDen (hn : N c n) (hm : N c m) :
    Q c (fun a => (DualGrid.weightDen (n a) (m a) : ℚ)) := by
  simp only [weightDen_rat]
  refine Q.prod hm.succ.fin _ ?_
  intro β d r hr _ _
  refine Q.prod (hn.fin.pull hr) _ ?_
  intro γ e s hs _ _
  refine Q.prod (hn.fin.pull (hr.trans hs)) _ ?_
  intro δ z t _ i hi
  have hval : N z (fun u => (i u).val) := hi
  exact hval.rat.add (Q.const z 1)

theorem grid_ready (hm : N c m) (hg : Enum c (fun a => Point (n a) (m a))) :
    ReadyMatrix c (fun a => gridMatrix (n a) (m a)) := by
  refine assembleMatrix hg _ ?_
  intro β d r hr y p hy hp
  simp only [gridMatrix_rat]
  refine Q.prod (hm.succ.fin.pull hr) _ ?_
  intro γ e s hs i hi
  refine Q.prod ((hp.pull hs).digit hi).fin _ ?_
  intro δ z t ht _ _
  exact (((hy.pull hs).digit hi).rat).pull ht

theorem ReadyMatrix.replaceCol {J : α → Type} [∀ a, Code (J a)] [∀ a, DecidableEq (J a)]
    {V : ∀ a, Matrix (J a) (J a) ℚ} {p : ∀ a, J a} {T : ∀ a, J a → ℚ}
    (hV : ReadyMatrix c V) (hj : Enum c J) (hp : Key c p) (hT : ReadyVector c T) :
    ReadyMatrix c (fun a => (V a).updateCol (p a) (T a)) := by
  refine assembleMatrix hj _ ?_
  intro β d r hr i j hi hk
  simp only [Matrix.updateCol_apply]
  exact Q.chooseEq hk (hp.pull hr) ((hT.pull hr).get hi) ((hV.pull hr).get hi hk)

variable [DualOps]

/-- Uniform scaled interpolation of any polynomial-time integer table,
with the integers encoded as rationals with denominator one. -/
theorem interpolate_ready (hn : N c n) (hm : N c m)
    (hg : Enum c (fun a => Point (n a) (m a)))
    {T : ∀ a, Buffer (n a) (m a)}
    (hT : ReadyVector c (fun a y => (T a y : ℚ))) :
    ReadyVector c (fun a p => (interpolate (T a) p : ℚ)) := by
  have hV := grid_ready hm hg
  have hD := Q.interpolationDen hn hm
  have hdet := Fast.det hV
  refine assembleVector hg _ ?_
  intro β d r hr p hp
  simp only [interpolate_cramer]
  have hcol := (hV.pull hr).replaceCol (hg.pull hr) hp (hT.pull hr)
  exact (hD.pull hr).mul ((Fast.det hcol).div (hdet.pull hr))

/-- Dense output for the dual decision call. The interpretation of this
table as integer polynomials is given by `QE.readout_interpolate`. -/
theorem dualBuffer_fast {A₀ : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
    {X : ∀ a, RatTuple (n a) (m a)} (hn : N c n) (hm : N c m)
    (hA : ReadyMatrix c A₀) (hX : Fast c (fun a => table fun l => mat (X a l)))
    (hg : Poly c (fun a => (n a + 1) ^ (m a + 1))) :
    Fast c (fun a => table fun p : Point (n a) (m a) =>
      Binary.rational (interpolate (sampleBuffer (A₀ a) (X a)) p : ℚ)) := by
  have ht := Enum.grid hn.succ hm.succ hg
  exact interpolate_ready hn hm ht (sampleBuffer_ready hn hm hA hX ht)

end SmoothedSDP.Uniform
