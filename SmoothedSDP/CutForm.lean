import SmoothedSDP.CutCandidate
import SmoothedSDP.CutGap
import SmoothedSDP.CutInverse
import SmoothedSDP.KeyRank

/-!
# Computing a rational separating functional

Try one direction for each possible last index in the ordered prefixes.
Sum the outer products of all directions with strictly negative quadratic
form. This avoids searching for the first failed pivot.
-/
noncomputable section
namespace SmoothedSDP
open Matrix Uniform

namespace Cut
variable {J : Type} [Fintype J] [DecidableEq J] [Code J]

def direction (A : Matrix J J ℚ) (i : J) := candidate A (shift A) rankKey i

def term (A : Matrix J J ℚ) (i : J) : Matrix J J ℚ :=
  let v := direction A i
  if v ⬝ᵥ (A *ᵥ v) < 0 then vecMulVec v v else 0

def normal (A : Matrix J J ℚ) := ∑ i, term A i

def bad (A : Matrix J J ℚ) := decide ((normal A * A).trace < 0)

def gradient (C A : Matrix J J ℚ) := if bad A then -normal A else C

end Cut

namespace Uniform
variable {α : Type} {c : Ctx α} {J : α → Type}
  [∀ a, Code (J a)] [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)]
  [Basic] [Closure] {A B : ∀ a, Matrix (J a) (J a) ℚ}
  {v u : ∀ a, J a → ℚ} {i : ∀ a, J a}

omit [∀ a, DecidableEq (J a)] in
theorem ReadyVector.dot (hv : ReadyVector c v) (hu : ReadyVector c u) :
    Q c (fun a => v a ⬝ᵥ u a) := by
  unfold dotProduct
  refine Q.sum (Fast.keys hv) _ ?_
  intro β d r hr j hj
  exact ((hv.pull hr).get hj).mul ((hu.pull hr).get hj)

omit [∀ a, DecidableEq (J a)] in
theorem ReadyMatrix.applyVec (hA : ReadyMatrix c A) (hv : ReadyVector c v) :
    ReadyVector c (fun a => A a *ᵥ v a) := by
  refine assembleVector hA.keys _ ?_
  intro β d r hr i hi
  simp only [mulVec,dotProduct]
  refine Q.sum (hA.keys.pull hr) _ ?_
  intro γ e s hs j hj
  exact ((hA.pull (hr.trans hs)).get (hi.pull hs) hj).mul ((hv.pull (hr.trans hs)).get hj)

omit [∀ a, DecidableEq (J a)] [∀ a, Fintype (J a)] in
theorem ReadyMatrix.minus (hA : ReadyMatrix c A) : ReadyMatrix c (fun a => -A a) := by
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr i j hi hj
  exact ((hA.pull hr).get hi hj).neg

omit [∀ a, Fintype (J a)] in
theorem Key.unitVec (he : Enum c J) (hi : Key c i) :
    ReadyVector c (fun a => Pi.single (i a) (1 : ℚ)) := by
  refine assembleVector he _ ?_
  intro β d r hr j hj
  simp only [Pi.single_apply]
  exact Q.chooseEq hj (hi.pull hr) (Q.const d 1) (Q.const d 0)

omit [∀ a, Fintype (J a)] in
theorem Key.prior (he : Enum c J) (hi : Key c i) :
    ReadyMatrix c (fun a => Cut.prior ℚ rankKey (i a)) := by
  refine assembleMatrix he _ ?_
  intro β d r hr j k hj hk
  have ht := hj.rank.lt (hi.rank.pull hr)
  have h : Q d (fun a => if rankKey (j a) < rankKey (i (r a)) then 1 else 0) := by
    refine (Q.select (b := fun a => decide (rankKey (j a) < rankKey (i (r a))))
      ht (Q.const d 1) (Q.const d 0)).congr ?_
    intro a
    simp
  simp only [Cut.prior,diagonal_apply]
  exact Q.chooseEq hj hk h (Q.const d 0)

theorem ReadyMatrix.direction (hA : ReadyMatrix c A) (hi : Key c i) :
    ReadyVector c (fun a => Cut.direction (A a) (i a)) := by
  have hP := Key.prior hA.keys hi
  have he := Key.unitVec hA.keys hi
  have hδ := Cut.shift_ready hA
  have hM : ReadyMatrix c (fun a => Cut.shifted (A a) (Cut.shift (A a))) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr j k hj hk
    exact ((hA.pull hr).get hj hk).add ((hδ.pull hr).mul (Q.eye hj hk))
  have hG := (hP.product hM).product hP
  have hK : ReadyMatrix c (fun a => Cut.block (A a) (Cut.shift (A a)) rankKey (i a)) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr j k hj hk
    exact ((hG.pull hr).get hj hk).add ((Q.eye hj hk).sub ((hP.pull hr).get hj hk))
  have hz := hK.inverse.applyVec (hP.applyVec (hM.applyVec he))
  refine assembleVector hA.keys _ ?_
  intro β d r hr j hj
  exact ((he.pull hr).get hj).sub ((hz.pull hr).get hj)

theorem ReadyMatrix.term (hA : ReadyMatrix c A) (hi : Key c i) :
    ReadyMatrix c (fun a => Cut.term (A a) (i a)) := by
  have hv := hA.direction hi
  have ht := (hv.dot (hA.applyVec hv)).negative
  have ho : ReadyMatrix c (fun a => vecMulVec (Cut.direction (A a) (i a))
      (Cut.direction (A a) (i a))) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr j k hj hk
    exact ((hv.pull hr).get hj).mul ((hv.pull hr).get hk)
  have hz : ReadyMatrix c (fun a => (0 : Matrix (J a) (J a) ℚ)) := by
    refine assembleMatrix hA.keys _ ?_
    intro β d r hr j k hj hk
    exact Q.const d 0
  refine (ht.cond ho hz).congr ?_
  intro a
  simp only [Cut.term,decide_eq_true_eq]
  split <;> rfl

theorem ReadyMatrix.normal (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => Cut.normal (A a)) := by
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr j k hj hk
  simp only [Cut.normal,Matrix.sum_apply]
  refine Q.sum (hA.keys.pull hr) _ ?_
  intro γ e s hs i hi
  exact ((hA.pull (hr.trans hs)).term hi).get (hj.pull hs) (hk.pull hs)

theorem ReadyMatrix.bad (hA : ReadyMatrix c A) :
    Fast c (fun a => [Cut.bad (A a)]) := (hA.normal.product hA).trace.negative

theorem ReadyMatrix.gradient (hB : ReadyMatrix c B) (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => Cut.gradient (B a) (A a)) := by
  refine (hA.bad.cond hA.normal.minus hB).congr ?_
  intro a
  simp only [Cut.gradient]
  split <;> rfl

end Uniform
end SmoothedSDP
