import SmoothedSDP.SignPatterns
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Polynomial sign tests for Schur complement predictions

For a pivot of size r, replacing one column by the affine vector b
preserves the degree bound r for its determinant. Cramer's rule therefore
gives a numerator of degree at most r+1 for the predicted residual. The
same bound works for an empty pivot and for either determinant sign.
-/

noncomputable section
namespace SmoothedSDP.Multi

open Finset Matrix MvPolynomial

variable {e r : ℕ} {I : Type}

/-- A square matrix with affine polynomial entries has determinant
of total degree at most its size. -/
theorem det_affine_degree (P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ))
    (hP : ∀ i j, (P i j).totalDegree ≤ 1) : P.det.totalDegree ≤ r := by
  have hc (z : ℤ) : (z : MvPolynomial (Fin e) ℝ).totalDegree = 0 := by
    rw [← map_intCast (C : ℝ →+* MvPolynomial (Fin e) ℝ), totalDegree_C]
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  rw [hc, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, (1 : ℕ) := sum_le_sum fun i _ => hP _ _
    _ = r := by simp

/-- Numerator after clearing the determinant, including the specified
multiplier and any affine correction in g. -/
def pivotNumerator (P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ))
    (a b : Fin r → MvPolynomial (Fin e) ℝ) (g : MvPolynomial (Fin e) ℝ) (c : ℝ) :=
  g * P.det - C c * ∑ j, a j * (P.updateCol j b).det

theorem pivotNumerator_degree (P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ))
    (a b : Fin r → MvPolynomial (Fin e) ℝ) (g : MvPolynomial (Fin e) ℝ) (c : ℝ)
    (hP : ∀ i j, (P i j).totalDegree ≤ 1)
    (ha : ∀ j, (a j).totalDegree ≤ 1) (hb : ∀ j, (b j).totalDegree ≤ 1)
    (hg : g.totalDegree ≤ 1) : (pivotNumerator P a b g c).totalDegree ≤ r + 1 := by
  have hcol (j) : (P.updateCol j b).det.totalDegree ≤ r := by
    apply det_affine_degree
    intro i k
    rw [updateCol_apply]
    split
    · exact hb i
    · exact hP i k
  unfold pivotNumerator
  rw [Nat.add_comm r]
  apply (totalDegree_sub _ _).trans
  refine max_le ((totalDegree_mul _ _).trans (Nat.add_le_add hg (det_affine_degree P hP))) ?_
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact totalDegree_finsetSum_le fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (ha j) (hcol j))

theorem eval_pivotNumerator (P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ))
    (a b : Fin r → MvPolynomial (Fin e) ℝ) (g : MvPolynomial (Fin e) ℝ) (c : ℝ)
    (x : Fin e → ℝ) (hx : (P.map (eval x)).det ≠ 0) :
    eval x (pivotNumerator P a b g c) / eval x P.det =
      eval x g - c * ((eval x ∘ a) ⬝ᵥ ((P.map (eval x))⁻¹ *ᵥ (eval x ∘ b))) := by
  let M := P.map (eval x)
  have hdet : eval x P.det = M.det := (eval x).map_det P
  have hsum : eval x (∑ j, a j * (P.updateCol j b).det) =
      (eval x ∘ a) ⬝ᵥ (M.cramer (eval x ∘ b)) := by
    simp only [map_sum, map_mul, RingHom.map_det, RingHom.mapMatrix_apply, map_updateCol,
      M, dotProduct, cramer_apply, Function.comp_apply]
  rw [pivotNumerator, map_sub, map_mul, map_mul, eval_C, hsum, hdet,
    ← M.det_smul_inv_mulVec_eq_cramer _ (isUnit_iff_ne_zero.mpr hx),
    dotProduct_smul, smul_eq_mul, div_eq_iff hx]
  unfold M
  ring

/-- All possible lists of tests in one level of Appendix E when the
preceding choices have been fixed. The comparisons include equality. -/
theorem pivot_patterns [Fintype I]
    (P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ))
    (a b : I → Fin r → MvPolynomial (Fin e) ℝ) (g : I → MvPolynomial (Fin e) ℝ)
    (c : I → ℝ) (ρ : ℝ)
    (hP : ∀ i j, (P i j).totalDegree ≤ 1)
    (ha : ∀ i j, (a i j).totalDegree ≤ 1) (hb : ∀ i j, (b i j).totalDegree ≤ 1)
    (hg : ∀ i, (g i).totalDegree ≤ 1) :
    ∃ S : Finset (I → Bool),
      S.card ≤ (1944 * (Fintype.card I + 1) * (r + 1)) ^ e ∧
      ∀ x : Fin e → ℝ, (P.map (eval x)).det ≠ 0 →
        (fun i => decide (|eval x (g i) - c i * ((eval x ∘ a i) ⬝ᵥ
          ((P.map (eval x))⁻¹ *ᵥ (eval x ∘ b i)))| ≤ ρ)) ∈ S := by
  let F := fun i => pivotNumerator P (a i) (b i) (g i) (c i)
  have hd (i) : (F i).totalDegree ≤ r + 1 :=
    pivotNumerator_degree P _ _ _ _ hP (ha i) (hb i) (hg i)
  obtain ⟨S, hs, hcov⟩ := abs_rational_patterns F (fun _ => P.det) (fun _ => ρ)
    hd (fun _ => (det_affine_degree P hP).trans (Nat.le_succ _))
  rw [max_eq_left (Nat.succ_pos _)] at hs
  refine ⟨S, hs, fun x hx => ?_⟩
  have hx' : eval x P.det ≠ 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact hx
  simpa only [F, eval_pivotNumerator _ _ _ _ _ _ hx] using hcov x (fun _ => hx')

end SmoothedSDP.Multi
