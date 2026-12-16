import SmoothedSDP.ExactProgramBase
import SmoothedSDP.UniformDualSamples

/-! Constructing the two bordered pencils from an ordinary input and a dyadic scale. -/

noncomputable section

namespace SmoothedSDP.Exact
open Matrix Uniform

section
variable {n m : ℕ}

theorem cast_border (z : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) :
    (border z H).map (Rat.cast : ℚ → ℝ) = border (z : ℝ) (H.map (Rat.cast : ℚ → ℝ)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [border]

theorem cast_base (A : Matrix (Fin n) (Fin n) ℚ) (dual : Bool) (t : ℚ) :
    (base A dual t).map (Rat.cast : ℚ → ℝ) =
      base (A.map (Rat.cast : ℚ → ℝ)) dual (t : ℝ) := by
  unfold base
  rw [cast_border, Rat.cast_zero]
  congr 1
  ext i j
  cases dual <;> simp

theorem cast_rows (b : Fin m → ℚ) (X : RatTuple n m) (dual : Bool) (t : ℚ) :
    realTuple (rows b X dual t) = rows (fun i => (b i : ℝ)) (realTuple X) dual (t : ℝ) := by
  funext i
  cases dual
  · simp only [realTuple, rows, Bool.false_eq_true, ↓reduceIte, cast_border, Rat.cast_neg]
    congr 1
    ext j k
    by_cases h : j = k <;> simp [h]
  · simp [realTuple, rows, cast_border]

private theorem border_apply (z : ℚ) (H : Matrix (Fin n) (Fin n) ℚ) (i j : Fin (n + 1)) :
    border z H i j =
      if i = 0 then (if j = 0 then z else 0)
      else ∑ u : Fin n, if i = u.succ then
        ∑ v : Fin n, if j = v.succ then H u v else 0
        else 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [border, Ne.symm (Fin.succ_ne_zero _)]

end

section
variable {α : Type} {c : Ctx α} [Basic] [Closure]
  {n m : α → ℕ} {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {X : ∀ a, RatTuple (n a) (m a)}
  {b : ∀ a, Fin (m a) → ℚ} {t : α → ℚ}

theorem ready_border (hn : N c n) (ht : Q c t) (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => border (t a) (A a)) := by
  refine assembleMatrix hn.succ.fin _ ?_
  intro β d r hr i j hi hj
  have hzero := Key.firstFin d (fun z => n (r z))
  simp only [border_apply]
  refine Q.chooseEq hi hzero (Q.chooseEq hj hzero (ht.pull hr) (Q.const _ 0)) ?_
  refine Q.sum (hn.fin.pull hr) _ ?_
  intro γ e s hs u hu
  refine Q.chooseEq (hi.pull hs) hu.nextFin ?_ (Q.const _ 0)
  refine Q.sum (hn.fin.pull (hr.trans hs)) _ ?_
  intro δ f l hl v hv
  exact Q.chooseEq (hj.pull (hs.trans hl)) hv.nextFin
    ((hA.pull ((hr.trans hs).trans hl)).get (hu.pull hl) hv) (Q.const _ 0)

theorem ready_base (hn : N c n) (hA : ReadyMatrix c A) (dual : Bool) (ht : Q c t) :
    ReadyMatrix c (fun a => base (A a) dual (t a)) := by
  refine ready_border hn (Q.const c 0) ?_
  refine assembleMatrix hn.fin _ ?_
  intro β d r hr i j hi hj
  cases dual
  · exact Q.const _ 0
  · exact (ht.pull hr).mul ((hA.pull hr).get hi hj)

theorem ready_rows (hn : N c n) (hm : N c m) (hb : ReadyVector c b) (hX : ReadyFamily c X)
    (dual : Bool) (ht : Q c t) :
    ReadyFamily c (fun a => rows (b a) (X a) dual (t a)) := by
  refine Fast.tabulate hm.fin (fun a i => mat (rows (b a) (X a) dual (t a) i)) ?_
  intro β d r hr i hi
  have hXi := (hX.pull hr).get hi
  have hbi := (hb.pull hr).get hi
  cases dual
  · simp only [rows, Bool.false_eq_true, ↓reduceIte]
    refine ready_border (hn.pull hr) hbi.neg ?_
    refine assembleMatrix (hn.fin.pull hr) _ ?_
    intro γ e s hs j k hj hk
    exact ((hXi.pull hs).get hj hk).sub
      (((ht.pull (hr.trans hs)).mul (hbi.pull hs)).mul (Q.eye hj hk))
  · exact ready_border (hn.pull hr) (Q.const _ 0) hXi

end
end SmoothedSDP.Exact
