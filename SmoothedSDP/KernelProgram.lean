import SmoothedSDP.KernelFormula
import SmoothedSDP.DetTime
import SmoothedSDP.UniformMaximum

/-!
# Uniform computation of the rational kernel projection

At index k the determinant recurrence gives the coefficient and the
matrix needed in the formula. A sum of absolute values detects a later
nonzero coefficient. Division by a zero coefficient contributes zero.
-/

noncomputable section
namespace SmoothedSDP.Uniform
open FL Finset

section
variable {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ)

private def tailNorm (k : Fin (Fintype.card I + 1)) : ℚ :=
  ∑ j, if k < j then |coef A j.val| else 0

private theorem tailNorm_iff (k : Fin (Fintype.card I + 1)) :
    ¬ 0 < tailNorm A k ↔ ∀ j, k < j → coef A j.val = 0 := by
  constructor
  · intro h j hj
    have hi : (if k < j then |coef A j.val| else 0) ≤ tailNorm A k :=
      single_le_sum (f := fun u => if k < u then |coef A u.val| else 0)
        (fun _ _ => by split <;> simp) (mem_univ j)
    rw [if_pos hj] at hi
    exact abs_nonpos_iff.mp (hi.trans (not_lt.mp h))
  · intro h
    have he : tailNorm A k = 0 := by
      apply sum_eq_zero
      intro j _
      split
      · next hj => simp [h j hj]
      · rfl
    simp [he]

private theorem proj_entry (x y : I) :
    Project.proj A x y = ∑ k : Fin (Fintype.card I + 1),
      if 0 < tailNorm A k then 0 else B A k.val x y / coef A k.val := by
  rw [Project.proj, Matrix.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  by_cases hz : coef A k.val = 0
  · simp [hz]
  by_cases ht : 0 < tailNorm A k
  · have hn := mt (tailNorm_iff A k).mpr (not_not.mpr ht)
    simp [ht, hn]
  · have he := (tailNorm_iff A k).mp ht
    rw [if_pos (And.intro hz he), if_neg ht, Matrix.smul_apply, smul_eq_mul,
      div_eq_mul_inv, mul_comm]

end

variable {α : Type} {c : Ctx α} {J : α → Type} [∀ a, Code (J a)]
  [∀ a, Fintype (J a)] [∀ a, DecidableEq (J a)] [Closure] [Basic]
  {A : ∀ a, Matrix (J a) (J a) ℚ} {k : ∀ a, Fin (Fintype.card (J a) + 1)}

theorem Det.coefficient_pair (hA : ReadyMatrix c A) (hk : Key c k) :
    ReadyMatrix c (fun a => B (A a) (k a).val) ∧ Q c (fun a => coef (A a) (k a).val) := by
  have hl := hA.length.add (Poly.const c 2)
  have hc : N c (fun a => (k a).val) := hk
  have hs := Fast.iterate (fun a => state (A a)) hc (start hA) (step A)
    (budget_poly hl) (fun a i hi => state_bound (A a)
      (hi.trans (Nat.le_of_lt_succ (k a).isLt))
      (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  unfold state at hs
  exact ⟨hs.second.second.first,hs.second.second.second⟩

private theorem tailNorm_ready (hA : ReadyMatrix c A) (hk : Key c k) :
    Q c (fun a => tailNorm (A a) (k a)) := by
  have ht := hA.keys.count.succ.fin
  have hc : N c (fun a => (k a).val) := hk
  unfold tailNorm
  refine Q.sum ht _ ?_
  intro β d r hr j hj
  have hq := (Det.coefficient_pair (hA.pull hr) hj).2.abs
  have hj' : N d (fun b => (j b).val) := hj
  refine (Q.select (b := fun b => decide (((k (r b)).val : ℚ) < (j b).val))
    ((hc.rat.pull hr).lt hj'.rat) hq (Q.const d 0)).congr ?_
  intro b
  simp

theorem ReadyMatrix.project (hA : ReadyMatrix c A) :
    ReadyMatrix c (fun a => Project.proj (A a)) := by
  have ht := hA.keys.count.succ.fin
  refine assembleMatrix hA.keys _ ?_
  intro β d r hr x y hx hy
  simp only [proj_entry]
  refine Q.sum (ht.pull hr) _ ?_
  intro γ e s hs j hj
  have hm := hA.pull (hr.trans hs)
  obtain ⟨hB,hc⟩ := Det.coefficient_pair hm hj
  have hq := (hB.get (hx.pull hs) (hy.pull hs)).div hc
  have hn := tailNorm_ready hm hj
  refine (Q.select (b := fun z => decide (0 < tailNorm (A (r (s z))) (j z)))
    ((Q.const e 0).lt hn) (Q.const e 0) hq).congr ?_
  intro z
  simp

end SmoothedSDP.Uniform
