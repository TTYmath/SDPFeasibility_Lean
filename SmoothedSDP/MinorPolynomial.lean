import SmoothedSDP.PivotPolynomial

/-!
# Polynomial determinants for the selected minor

The matrix and right-hand side are evaluated with the same scalar factor.
Column replacement preserves this scaling, so the two determinant factors
cancel and give the required inverse coordinate.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix MvPolynomial Finset

variable {I : Type} [Fintype I] [DecidableEq I] {n e : ℕ}

/-- The determinant of the polynomial minor has degree at most 2n^5. -/
theorem det_poly_bound (Dp : Matrix I I (MvPolynomial (Fin e) ℝ))
    (hc : Fintype.card I ≤ n ^ 2)
    (hd : ∀ i j, (Dp i j).totalDegree ≤ 2 * n ^ 3) :
    Dp.det.totalDegree ≤ 2 * n ^ 5 := by
  have hz (z : ℤ) : (z : MvPolynomial (Fin e) ℝ).totalDegree = 0 := by
    rw [← map_intCast (C : ℝ →+* MvPolynomial (Fin e) ℝ), totalDegree_C]
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  rw [hz, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, 2 * n ^ 3 := sum_le_sum fun _ _ => hd _ _
    _ = Fintype.card I * (2 * n ^ 3) := by rw [sum_const, card_univ, smul_eq_mul]
    _ ≤ n ^ 2 * (2 * n ^ 3) := Nat.mul_le_mul_right _ hc
    _ = 2 * n ^ 5 := by ring

/-- Replacing one column by a vector of the same degree preserves the bound. -/
theorem replacement_bound (Dp : Matrix I I (MvPolynomial (Fin e) ℝ))
    (b : I → MvPolynomial (Fin e) ℝ) (a : I) (hc : Fintype.card I ≤ n ^ 2)
    (hd : ∀ i j, (Dp i j).totalDegree ≤ 2 * n ^ 3)
    (hb : ∀ i, (b i).totalDegree ≤ 2 * n ^ 3) :
    (Dp.updateCol a b).det.totalDegree ≤ 2 * n ^ 5 := by
  apply det_poly_bound _ hc
  intro i j
  rw [updateCol_apply]
  split
  · exact hb i
  · exact hd i j

theorem eval_smul_det (Dp : Matrix I I (MvPolynomial (Fin e) ℝ))
    (θ : Fin e → ℝ) (u : ℝ) (D : Matrix I I ℝ)
    (he : ∀ i j, eval θ (Dp i j) = u * D i j) :
    eval θ Dp.det = u ^ Fintype.card I * D.det := by
  have h : Dp.map (eval θ) = u • D := Matrix.ext fun i j => he i j
  rw [RingHom.map_det, RingHom.mapMatrix_apply, h, Matrix.det_smul]

/-- Cramer's formula for the original linear system after a common,
nonzero scaling of both the matrix and the right-hand side. -/
theorem evaluation_scale (Dp : Matrix I I (MvPolynomial (Fin e) ℝ))
    (θ : Fin e → ℝ) (u : ℝ) (D : Matrix I I ℝ) (hu : u ≠ 0) (hd : D.det ≠ 0)
    (he : ∀ i j, eval θ (Dp i j) = u * D i j) :
    eval θ Dp.det ≠ 0 ∧
      ∀ (b : I → MvPolynomial (Fin e) ℝ) (v : I → ℝ),
        (∀ i, eval θ (b i) = u * v i) → ∀ a,
          eval θ (Dp.updateCol a b).det / eval θ Dp.det = (D⁻¹ *ᵥ v) a := by
  have hdet := eval_smul_det Dp θ u D he
  have hn : eval θ Dp.det ≠ 0 := hdet.trans_ne (mul_ne_zero (pow_ne_zero _ hu) hd)
  refine ⟨hn, ?_⟩
  intro b v hb a
  have hcol (i j : I) : eval θ (Dp.updateCol a b i j) = u * D.updateCol a v i j := by
    by_cases hj : j = a
    · subst j
      rw [updateCol_self, updateCol_self, hb]
    · rw [updateCol_ne hj, updateCol_ne hj, he]
  have hc := congrFun (D.det_smul_inv_mulVec_eq_cramer v (isUnit_iff_ne_zero.mpr hd)) a
  rw [Pi.smul_apply, smul_eq_mul, cramer_apply] at hc
  rw [div_eq_iff hn, hdet, eval_smul_det _ θ u _ hcol, ← hc]
  ring

end SmoothedSDP.Lattice
