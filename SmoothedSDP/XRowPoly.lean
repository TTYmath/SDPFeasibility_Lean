import SmoothedSDP.XBasis
import SmoothedSDP.XRow

/-!
# Polynomial description of the reverse residual

Clearing the square of the common denominator leaves a linear function
of the trailing symmetric coefficients and the scalar u.
-/

noncomputable section
namespace SmoothedSDP.Lattice.XBasis
open Matrix MvPolynomial Finset Multi

variable {n m E r : ℕ} (D : XBasis n E)
  (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (b δ : Fin m → ℝ)
  (P : Matrix (Fin n) (Fin n) ℝ)

def entryPoly (x : XOrd n r → ℝ) (a c : Fin n) : MvPolynomial (Fin E) ℝ :=
  ∑ j, (∑ i, D.F a i * C (gBlock x i j)) * D.F c j

theorem entry_degree (x : XOrd n r → ℝ) (a c : Fin n) :
    (D.entryPoly x a c).totalDegree ≤ 2 * n ^ 3 := by
  rw [two_mul]
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans
    (Nat.add_le_add ?_ (D.hF _ _))
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,Nat.add_zero]
  exact D.hF _ _

theorem eval_entry (x : XOrd n r → ℝ) (θ : Fin E → ℝ) (a c : Fin n) :
    eval θ (D.entryPoly x a c) / eval θ (D.q ^ 2) = D.lift θ x a c := by
  simp only [entryPoly, lift, mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    map_sum,map_mul,eval_C, sum_div,div_mul_eq_mul_div,mul_div_mul_comm,sq]

def tracePoly (x : XOrd n r → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin E) ℝ :=
  ∑ i, ∑ j, C (M i j) * D.entryPoly x j i

theorem trace_degree (x : XOrd n r → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    (D.tracePoly x M).totalDegree ≤ 2 * n ^ 3 := by
  refine totalDegree_finsetSum_le fun i _ => totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact D.entry_degree _ _ _

theorem eval_trace (x : XOrd n r → ℝ) (θ : Fin E → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    eval θ (D.tracePoly x M) / eval θ (D.q ^ 2) = (M * D.lift θ x).trace := by
  simp only [tracePoly, map_sum,map_mul,eval_C,Finset.sum_div,mul_div_assoc,D.eval_entry,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

def poly (x : XOrd n r → ℝ) : MvPolynomial (Fin E) ℝ :=
  D.tracePoly x P + ∑ j, C (δ j) * (D.tracePoly x (V j) - C (x none * b j) * D.q ^ 2)

theorem poly_degree (x : XOrd n r → ℝ) : (D.poly V b δ P x).totalDegree ≤ 2 * n ^ 3 := by
  refine (totalDegree_add _ _).trans (max_le (D.trace_degree _ _) ?_)
  refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_sub _ _).trans (max_le (D.trace_degree _ _) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ D.hq)

theorem eval_poly (x : XOrd n r → ℝ) (θ : Fin E → ℝ) (hq : eval θ D.q ≠ 0) :
    eval θ (D.poly V b δ P x) / eval θ (D.q ^ 2) = xRow V b δ (D.lift θ x) (x none) P := by
  have hq' : eval θ (D.q^2) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hq
  simp only [poly,map_add,map_sum,map_mul,map_sub,eval_C,add_div,Finset.sum_div,
    D.eval_trace,xRow]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_div_assoc,sub_div,D.eval_trace,mul_div_cancel_right₀ _ hq']

private def residualLinear (r : ℕ) (θ : Fin E → ℝ) : (XOrd n r → ℝ) →ₗ[ℝ] ℝ where
  toFun x := xRow V b δ (D.lift θ x) (x none) P
  map_add' x y := by
    have ha : gBlock (x+y) = gBlock x + gBlock y := by
      ext i j
      simp only [gBlock,Matrix.add_apply,of_apply,Pi.add_apply]
      split <;> simp
    simp only [lift,ha,xRow,trace_add,Pi.add_apply,add_mul,
      add_sub_add_comm,mul_add,sum_add_distrib]
    ring
  map_smul' c x := by
    have ha : gBlock (c • x) = c • gBlock x := by
      ext i j
      simp only [gBlock,Matrix.smul_apply,of_apply,Pi.smul_apply]
      split <;> simp
    simp only [lift,ha,xRow,Matrix.mul_smul,Matrix.smul_mul,trace_smul,Pi.smul_apply,
      smul_eq_mul,RingHom.id_apply,mul_assoc,← mul_sub]
    rw [mul_add,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem linear_coeff (x : XOrd n r → ℝ) (θ : Fin E → ℝ) (hq : eval θ D.q ≠ 0) :
    xRow V b δ (D.lift θ x) (x none) P =
      (∑ j, eval θ (D.poly V b δ P (Pi.single j 1)) * x j) / eval θ (D.q ^ 2) := by
  classical
  let f := D.residualLinear V b δ P r θ
  have hx : ∑ j, x j • (Pi.single j (1:ℝ) : XOrd n r → ℝ) = x := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrArg f hx.symm
  rw [map_sum] at he
  refine he.trans ?_
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm,← div_mul_eq_mul_div,D.eval_poly _ _ _ _ _ _ hq]
  rfl

end SmoothedSDP.Lattice.XBasis
