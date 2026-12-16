import SmoothedSDP.ColumnModel
import SmoothedSDP.CorePolynomial
import SmoothedSDP.PivotPolynomial
import SmoothedSDP.MinorPolynomial
import SmoothedSDP.CenterPencil

/-!
# A common polynomial model for a fixed choice of independent columns

The numerator of the LDL factor scales each core measurement by the
square of its denominator. Use that same scale for the error coordinates.
The replacement determinants then evaluate to the inverse of the chosen
minor and the coefficients of its transformed center.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix MvPolynomial Finset

variable {n m e ℓ N s : ℕ}

/-- Recombine the columnwise Cramer identities into one linear pencil. -/
private theorem offset_of_coefficients {k : BandShape n m} (M : ColumnModel k e)
    (θ : Fin e → ℝ) (D : Matrix (Positions k) (Positions k) ℝ)
    (Y : Fin m → Positions k → ℝ) (y : Positions k → ℝ)
    (hv : ∀ a j, eval θ (M.vec a j) / eval θ M.den = (D⁻¹ *ᵥ Y j) a)
    (hs : ∀ a, eval θ (M.scalar a) / eval θ M.den = (D⁻¹ *ᵥ y) a)
    (x : Fin m → ℝ) (t : ℝ) :
    M.offset θ x t = D⁻¹ *ᵥ ((∑ j, x j • Y j) + t • y) := by
  funext a
  simp only [ColumnModel.offset, add_div, sum_div, ← div_mul_eq_mul_div, hv, hs,
    Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [mul_comm]

/-- One model for all parameter choices, including all admissible
factorizations, at the fixed minor and observed part of the second draw. -/
theorem construct_model (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : BandShape n m) (z : MatrixRecord n e)
    (B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ)
    (T : Matrix (Fin (triangleDim n)) (ColIndex n e) ℝ) (V : FirstDraw n m (2 ^ ℓ))
    (f : Positions k ↪ ColIndex n e) (P : Draw m (triangleDim n - e) ℓ) :
    ∃ M : ColumnModel k e, ∀ (θ : Fin e → ℝ) (L : Matrix (Fin n) (Fin n) ℝ),
      let r := labelRadius N s
      let H := fromCoords ((toReal z.2)ᵀ *ᵥ θ) + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
      let D := (coreOp (k.k (levels m)) L * T).submatrix id f
      H.PosDef → H = L * diagonal (pivotValue H z.1) * Lᵀ → (∀ i, L (z.1 i) i = 1) →
      (∀ i j, i < j → L (z.1 i) j = 0) → D.det ≠ 0 →
      eval θ M.den ≠ 0 ∧ M.invMat θ = D⁻¹ ∧
        ∀ x t, M.offset θ x t = D⁻¹ *ᵥ minorCenter A₀ A k B V f P L x t := by
  obtain ⟨F, q, hF, hq, hldl⟩ := ldl_polynomial z.1 z.2 (labelRadius N s)
  obtain ⟨S, hS⟩ := center_pencil A₀ A k B V f P
  let a := k.k (levels m)
  let Dp : Matrix (Positions k) (Positions k) (Coef e) :=
    Matrix.of fun i j => polyCore a F (ordinary (T.col (f j))) i
  let E (j i : Positions k) : Coef e := if i = j then q ^ 2 else 0
  have hDp (i j) : (Dp i j).totalDegree ≤ 2 * n ^ 3 :=
    polyCore_degree a F _ hF i
  have hE (j i) : (E j i).totalDegree ≤ 2 * n ^ 3 := by
    unfold E
    split
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hq)
    · simp
  let M : ColumnModel k e :=
    { den := Dp.det
      vec := fun i j => (Dp.updateCol i (polyCore a F (S j))).det
      scalar := fun i => (Dp.updateCol i (polyCore a F A₀)).det
      err := fun i j => (Dp.updateCol i (E j)).det
      den_deg := det_poly_bound Dp (positions_le k) hDp
      vec_deg := fun i j => replacement_bound Dp _ i (positions_le k) hDp
        (polyCore_degree a F (S j) hF)
      scalar_deg := fun i => replacement_bound Dp _ i (positions_le k) hDp
        (polyCore_degree a F A₀ hF)
      err_deg := fun i j => replacement_bound Dp _ i (positions_le k) hDp (hE j) }
  refine ⟨M, ?_⟩
  intro θ L r H D hp heq hd hu hn
  obtain ⟨hqn, hf⟩ := hldl θ L hp heq hd hu
  have hcol (i j : Positions k) : eval θ (Dp i j) = eval θ q ^ 2 * D i j := by
    have he : D i j = coreMap a L (ordinary (T.col (f j))) i :=
      congrFun (coreOp_mul_column a L T (f j)) i
    rw [he]
    exact eval_polyCore a F _ θ L _ hf i
  obtain ⟨hne, hsolve⟩ := evaluation_scale Dp θ (eval θ q ^ 2) D
    (pow_ne_zero _ hqn) hn hcol
  refine ⟨hne, ?_, ?_⟩
  · ext i j
    have he (l) : eval θ (E j l) = eval θ q ^ 2 * (Pi.single j 1 : Positions k → ℝ) l := by
      by_cases h : l = j <;> simp [E, h]
    have h := hsolve (E j) (Pi.single j 1) he i
    rw [Matrix.mulVec_single_one] at h
    exact h
  · intro x t
    rw [hS]
    exact offset_of_coefficients M θ D _ _
      (fun i j => hsolve _ _ (eval_polyCore a F (S j) θ L _ hf) i)
      (fun i => hsolve _ _ (eval_polyCore a F A₀ θ L _ hf) i) x t

end SmoothedSDP.Lattice
