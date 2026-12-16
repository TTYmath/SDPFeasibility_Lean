import SmoothedSDP.XContact

/-!
# Affine polynomial pencil for the vector case

The first coordinate is the homogeneous scalar t, and the remaining
coordinates parametrize the row space of the integer dictionary.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix MvPolynomial

variable {n m e : ℕ}

def vectorX (Q : Matrix (Fin e) (Fin m) ℤ) (θ : Fin (e + 1) → ℝ) : Fin m → ℝ :=
  (toReal Q)ᵀ *ᵥ fun j => θ j.succ

theorem exists_vectorX {Q : Matrix (Fin e) (Fin m) ℤ} {x : Fin m → ℝ}
    (hx : x ∈ realRowSpace Q) (t : ℝ) : ∃ θ, vectorX Q θ = x ∧ θ 0 = t := by
  obtain ⟨y,rfl⟩ := (mem_realRowSpace Q x).mp hx
  exact ⟨Fin.cons t y, by simp [vectorX], rfl⟩

def vectorXPoly (Q : Matrix (Fin e) (Fin m) ℤ) (j : Fin m) : MvPolynomial (Fin (e + 1)) ℝ :=
  ∑ i : Fin e, C (toReal Q i j) * X i.succ

theorem eval_vectorXPoly (Q : Matrix (Fin e) (Fin m) ℤ) (θ : Fin (e + 1) → ℝ) (j : Fin m) :
    eval θ (vectorXPoly Q j) = vectorX Q θ j := by
  simp only [vectorXPoly, vectorX, map_sum, map_mul, eval_C, eval_X, mulVec, dotProduct,
    transpose_apply]

theorem vectorXPoly_degree (Q : Matrix (Fin e) (Fin m) ℤ) (j : Fin m) :
    (vectorXPoly Q j).totalDegree ≤ 1 := by
  refine totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, totalDegree_X, zero_add]

variable (N s : ℕ) (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
  (A₀ : Matrix (Fin n) (Fin n) ℝ) (Q : Matrix (Fin e) (Fin m) ℤ)

def starPoly : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (e + 1)) ℝ) :=
  Matrix.of fun i j =>
    (∑ l, vectorXPoly Q l * C (V l i j)) + X 0 * C (A₀ i j) +
      C (((precisionBase N ^ (s - 2))⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)) i j)

theorem eval_starPoly (θ : Fin (e + 1) → ℝ) (i j : Fin n) :
    eval θ (starPoly N s V A₀ Q i j) = xStar N s V A₀ (vectorX Q θ) (θ 0) i j := by
  simp only [starPoly, of_apply, map_sum, map_add, map_mul, eval_C, eval_X, eval_vectorXPoly,
    xStar, Sign.pencil, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem starPoly_degree (i j : Fin n) : (starPoly N s V A₀ Q i j).totalDegree ≤ 1 := by
  rw [starPoly, of_apply]
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
    (max_le ?_ ?_)) (by rw [totalDegree_C]; decide))
  · refine totalDegree_finsetSum_le fun l _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.add_zero]
    exact vectorXPoly_degree Q _
  · exact (totalDegree_mul _ _).trans (by simp)

end SmoothedSDP.Lattice
