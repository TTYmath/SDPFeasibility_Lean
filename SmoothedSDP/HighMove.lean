import SmoothedSDP.HighRoundEntry

/-!
# Translations supported on given subspaces

A translation is supported on the current column and row spaces and
has a uniform bilinear estimate. Reversing orientation interchanges
the spaces. A sum of later translations can use the same estimate
after enlarging the spaces to those of the current step.
-/

noncomputable section
namespace SmoothedSDP.Translation

open Matrix Finset
open scoped RealInnerProductSpace

variable {p d : ℕ}

/-- Support and operator bound of an integer translation. -/
structure Steered (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d)) (M : ℝ)
    (D : Matrix (Fin p) (Fin d) ℤ) : Prop where
  cols : ∀ j, eu (D.col j) ∈ L
  rows : ∀ i, eu (D.row i) ∈ K
  bound : ∀ x y, |matrixEval D x y| ≤ M * ‖x‖ * ‖y‖

namespace Steered

variable {L L' : Submodule ℝ (E p)} {K K' : Submodule ℝ (E d)}
  {M M' : ℝ} {D D' : Matrix (Fin p) (Fin d) ℤ}

theorem zero (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d)) : Steered L K 0 0 := by
  have he {r : ℕ} : eu (0 : Fin r → ℤ) = 0 := by ext; simp
  refine ⟨fun _ => ?_, fun _ => ?_, fun x y => ?_⟩
  · change eu (0 : Fin p → ℤ) ∈ L
    rw [he]
    exact L.zero_mem
  · change eu (0 : Fin d → ℤ) ∈ K
    rw [he]
    exact K.zero_mem
  · simp [matrixEval_apply]

private theorem eu_add {r : ℕ} (x y : Fin r → ℤ) : eu (x + y) = eu x + eu y := by
  ext; simp

private theorem eu_neg {r : ℕ} (x : Fin r → ℤ) : eu (-x) = -eu x := by
  ext; simp

theorem add (h : Steered L K M D) (h' : Steered L K M' D') :
    Steered L K (M + M') (D + D') := by
  refine ⟨fun j => ?_, fun i => ?_, fun x y => ?_⟩
  · change eu (D.col j + D'.col j) ∈ L
    rw [eu_add]
    exact L.add_mem (h.cols j) (h'.cols j)
  · change eu (D.row i + D'.row i) ∈ K
    rw [eu_add]
    exact K.add_mem (h.rows i) (h'.rows i)
  · rw [matrixEval_add, LinearMap.add_apply, LinearMap.add_apply, add_mul, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (h.bound x y) (h'.bound x y))

theorem neg (h : Steered L K M D) : Steered L K M (-D) := by
  refine ⟨fun j => ?_, fun i => ?_, fun x y => ?_⟩
  · change eu (-D.col j) ∈ L
    rw [eu_neg]
    exact L.neg_mem (h.cols j)
  · change eu (-D.row i) ∈ K
    rw [eu_neg]
    exact K.neg_mem (h.rows i)
  · rw [matrixEval_neg, LinearMap.neg_apply, LinearMap.neg_apply, abs_neg]
    exact h.bound x y

theorem sub (h : Steered L K M D) (h' : Steered L K M' D') :
    Steered L K (M + M') (D - D') := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem transpose (h : Steered L K M D) : Steered K L M Dᵀ := by
  refine ⟨h.rows, h.cols, fun y x => ?_⟩
  rw [matrixEval_transpose, mul_right_comm]
  exact h.bound x y

theorem neg_transpose (h : Steered L K M D) : Steered K L M (-Dᵀ) := h.transpose.neg

theorem mono (h : Steered L K M D) (hL : L ≤ L') (hK : K ≤ K') (hM : M ≤ M') :
    Steered L' K' M' D :=
  ⟨fun j => hL (h.cols j), fun i => hK (h.rows i), fun x y =>
    (h.bound x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _))⟩

theorem sum {ι : Type*} {M : ι → ℝ} {D : ι → Matrix (Fin p) (Fin d) ℤ}
    (I : Finset ι) (h : ∀ i ∈ I, Steered L K (M i) (D i)) :
    Steered L K (∑ i ∈ I, M i) (∑ i ∈ I, D i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact zero L K
  | @insert i I hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sum_const {ι : Type*} {D : ι → Matrix (Fin p) (Fin d) ℤ}
    (I : Finset ι) (h : ∀ i ∈ I, Steered L K M (D i)) :
    Steered L K (I.card * M) (∑ i ∈ I, D i) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using sum (M := fun _ => M) I h

theorem project_left (h : Steered L K M D) (x : E p) (y : E d) :
    matrixEval D (L.starProjection x) y = matrixEval D x y := by
  rw [matrixEval_cols, matrixEval_cols]
  refine sum_congr rfl fun j _ => ?_
  have hz := Submodule.starProjection_inner_eq_zero x _ (h.cols j)
  rw [inner_sub_left, sub_eq_zero] at hz
  rw [hz]

theorem project_right (h : Steered L K M D) (x : E p) (y : E d) :
    matrixEval D x (K.starProjection y) = matrixEval D x y := by
  rw [← matrixEval_transpose, h.transpose.project_left, matrixEval_transpose]

theorem project (h : Steered L K M D) (x : E p) (y : E d) :
    matrixEval D (L.starProjection x) (K.starProjection y) = matrixEval D x y := by
  rw [h.project_left, h.project_right]

theorem project_bound (h : Steered L K M D) (x : E p) (y : E d) :
    |matrixEval D x y| ≤ M * ‖L.starProjection x‖ * ‖K.starProjection y‖ := by
  rw [← h.project]
  exact h.bound _ _

theorem entry (h : Steered L K M D) (i : Fin p) (j : Fin d) : |(D i j : ℝ)| ≤ M :=
  matrixEval_entry_bound h.bound i j

end Steered
end SmoothedSDP.Translation
