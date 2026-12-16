import SmoothedSDP.PivotPatterns
import SmoothedSDP.Sections

/-!
# Retaining integer labels by a Schur complement prediction

An unordered entry stores the coefficient of the corresponding symmetric
perturbation. Recovering the matrix halves each off-diagonal entry and
adds the shift t on the diagonal. The predictor uses only the previously
recorded rows. Its polynomial sign bound applies to arbitrary finite lists
of proposed labels, without a genericity condition on the parameters.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix MvPolynomial

variable {n p e r : ℕ} {I : Type}

/-- The shifted symmetric matrix encoded by the coefficient labels. -/
def labelMatrix (idx : Fin n → Fin n → Fin p) (z : Fin p → Fin e → ℤ)
    (θ : Fin e → ℝ) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let a := realVec (z (idx i j)) ⬝ᵥ θ
    if i = j then a + t else a / 2

theorem labelMatrix_symm (idx : Fin n → Fin n → Fin p)
    (hs : ∀ i j, idx i j = idx j i) (z : Fin p → Fin e → ℤ)
    (θ : Fin e → ℝ) (t : ℝ) : (labelMatrix idx z θ t).IsSymm := by
  ext i j
  simp only [transpose_apply, labelMatrix, of_apply, hs j i, eq_comm (a := j) (b := i)]

/-- Column i restricted to the previously pivoted rows. -/
def crossColumn (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n) (i : Fin n) :=
  fun l => H (u l) i

/-- The (i,j) entry of the prediction in shifted matrix coordinates. -/
def pivotEntry (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n) (i j : Fin n) :=
  crossColumn H u i ⬝ᵥ ((H.submatrix u u)⁻¹ *ᵥ crossColumn H u j)

/-- Undo the diagonal shift and return to coefficient coordinates. -/
def predicted (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin r → Fin n)
    (i j : Fin n) (t : ℝ) :=
  (if i = j then (1 : ℝ) else 2) * (pivotEntry H u i j - if i = j then t else 0)

variable (idx : Fin n → Fin n → Fin p) (z z' : Fin p → Fin e → ℤ)
  (θ : Fin e → ℝ) (t : ℝ) (u : Fin r → Fin n)

theorem pivotBlock_congr (h : ∀ l k, z (idx (u l) k) = z' (idx (u l) k)) :
    (labelMatrix idx z θ t).submatrix u u = (labelMatrix idx z' θ t).submatrix u u := by
  ext l k
  simp only [submatrix_apply, labelMatrix, of_apply, h]

theorem crossColumn_congr (h : ∀ l k, z (idx (u l) k) = z' (idx (u l) k)) (i : Fin n) :
    crossColumn (labelMatrix idx z θ t) u i = crossColumn (labelMatrix idx z' θ t) u i := by
  funext l
  simp only [crossColumn, labelMatrix, of_apply, h]

/-- Labels outside the preceding pivot rows do not affect predictions. -/
theorem predicted_congr (h : ∀ l k, z (idx (u l) k) = z' (idx (u l) k)) (i j : Fin n) :
    predicted (labelMatrix idx z θ t) u i j t = predicted (labelMatrix idx z' θ t) u i j t := by
  unfold predicted pivotEntry
  rw [pivotBlock_congr idx z z' θ t u h, crossColumn_congr idx z z' θ t u h i,
    crossColumn_congr idx z z' θ t u h j]

/-- The true label passes the list test whenever the Schur complement
entry has modulus at most ρ. -/
theorem prediction_retains (i j : Fin n) {ρ : ℝ}
    (h : |labelMatrix idx z θ t i j - pivotEntry (labelMatrix idx z θ t) u i j| ≤ ρ) :
    |realVec (z (idx i j)) ⬝ᵥ θ - predicted (labelMatrix idx z θ t) u i j t| ≤ 2 * ρ := by
  let a := realVec (z (idx i j)) ⬝ᵥ θ
  let b := pivotEntry (labelMatrix idx z θ t) u i j
  change |(if i = j then a + t else a / 2) - b| ≤ ρ at h
  change |a - (if i = j then (1 : ℝ) else 2) * (b - if i = j then t else 0)| ≤ 2 * ρ
  by_cases hij : i = j
  · rw [if_pos hij] at h
    rw [if_pos hij, if_pos hij, one_mul, show a - (b - t) = a + t - b by ring]
    linarith [abs_nonneg (a + t - b)]
  · rw [if_neg hij] at h
    rw [if_neg hij, if_neg hij, sub_zero, show a - 2 * b = 2 * (a / 2 - b) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- Linear form associated to a proposed integer label. -/
def labelPoly (q : Fin e → ℤ) : MvPolynomial (Fin e) ℝ :=
  ∑ k, C (realVec q k) * X k

theorem labelPoly_degree (q : Fin e → ℤ) : (labelPoly q).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

theorem eval_labelPoly (q : Fin e → ℤ) :
    eval θ (labelPoly q) = realVec q ⬝ᵥ θ := by
  simp only [labelPoly, map_sum, map_mul, eval_C, eval_X, dotProduct]

private def entryPoly (i j : Fin n) : MvPolynomial (Fin e) ℝ :=
  if i = j then labelPoly (z (idx i j)) + C t
  else C ((2 : ℝ)⁻¹) * labelPoly (z (idx i j))

private theorem entryPoly_degree (i j : Fin n) :
    (entryPoly idx z t i j).totalDegree ≤ 1 := by
  unfold entryPoly
  split
  · exact (totalDegree_add _ _).trans (max_le (labelPoly_degree _) (by simp))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact labelPoly_degree _

private theorem eval_entryPoly (i j : Fin n) :
    eval θ (entryPoly idx z t i j) = labelMatrix idx z θ t i j := by
  simp only [entryPoly, labelMatrix, of_apply, apply_ite (eval θ), map_add, eval_labelPoly,
    eval_C, map_mul, div_eq_inv_mul]

/-- With the labels on the pivot rows fixed, the possible lists of accepted
candidates are controlled by the rank of the pivot block and the number of
parameters. The index type may contain repeated matrix positions. -/
theorem prediction_patterns [Fintype I]
    (idx : Fin n → Fin n → Fin p) (z : Fin p → Fin e → ℤ)
    (u : Fin r → Fin n) (i j : I → Fin n) (q : I → Fin e → ℤ) (t ρ : ℝ) :
    ∃ S : Finset (I → Bool), S.card ≤ (1944 * (Fintype.card I + 1) * (r + 1)) ^ e ∧
      ∀ θ : Fin e → ℝ, ((labelMatrix idx z θ t).submatrix u u).det ≠ 0 →
        (fun a => decide (|realVec (q a) ⬝ᵥ θ -
          predicted (labelMatrix idx z θ t) u (i a) (j a) t| ≤ 2 * ρ)) ∈ S := by
  let P : Matrix (Fin r) (Fin r) (MvPolynomial (Fin e) ℝ) :=
    Matrix.of fun l k => entryPoly idx z t (u l) (u k)
  let a := fun (k : I) (l : Fin r) => entryPoly idx z t (u l) (i k)
  let b := fun (k : I) (l : Fin r) => entryPoly idx z t (u l) (j k)
  let g := fun k => labelPoly (q k) + C (if i k = j k then t else 0)
  let c := fun k => if i k = j k then (1 : ℝ) else 2
  have hg (k) : (g k).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (labelPoly_degree _) (by simp))
  obtain ⟨S, hs, hc⟩ := Multi.pivot_patterns P a b g c (2 * ρ)
    (fun l k => entryPoly_degree idx z t (u l) (u k))
    (fun k l => entryPoly_degree idx z t (u l) (i k))
    (fun k l => entryPoly_degree idx z t (u l) (j k)) hg
  refine ⟨S, hs, fun θ hθ => ?_⟩
  have hP : P.map (eval θ) = (labelMatrix idx z θ t).submatrix u u := by
    ext l k
    exact eval_entryPoly idx z θ t (u l) (u k)
  have ha (k) : eval θ ∘ a k = crossColumn (labelMatrix idx z θ t) u (i k) :=
    funext fun l => eval_entryPoly idx z θ t (u l) (i k)
  have hb (k) : eval θ ∘ b k = crossColumn (labelMatrix idx z θ t) u (j k) :=
    funext fun l => eval_entryPoly idx z θ t (u l) (j k)
  have heq (k) : eval θ (g k) - c k * ((eval θ ∘ a k) ⬝ᵥ
      ((P.map (eval θ))⁻¹ *ᵥ (eval θ ∘ b k))) =
      realVec (q k) ⬝ᵥ θ - predicted (labelMatrix idx z θ t) u (i k) (j k) t := by
    rw [hP, ha, hb]
    simp only [g, map_add, eval_labelPoly, eval_C, predicted, pivotEntry, c]
    split <;> ring
  simpa only [heq] using hc θ (by rw [hP]; exact hθ)

end SmoothedSDP.Lattice
