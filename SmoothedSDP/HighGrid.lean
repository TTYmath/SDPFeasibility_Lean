import SmoothedSDP.Grid

/-!
# Integer arrays on the enlarged grid of Appendix C

The grid includes the lower endpoint and excludes the upper endpoint.
There are exactly H+2R choices at each of the md positions.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset Real

variable {n m d H R : ℕ}

private def expandedArray (H R : ℕ) (v : Fin m × Fin d → Fin (H + 2 * R)) :
    Matrix (Fin m) (Fin d) ℤ :=
  Matrix.of fun i j => ((v (i, j)).val : ℤ) - R

def expandedGrid (m d H R : ℕ) : Finset (Matrix (Fin m) (Fin d) ℤ) :=
  univ.image (expandedArray (m := m) (d := d) H R)

theorem mem_expandedGrid {u : Matrix (Fin m) (Fin d) ℤ} :
    u ∈ expandedGrid m d H R ↔ ∀ i j, -(R : ℤ) ≤ u i j ∧ u i j < (H : ℤ) + R := by
  constructor
  · intro h
    obtain ⟨v, _, rfl⟩ := mem_image.mp h
    intro i j
    rw [expandedArray, of_apply]
    have := (v (i, j)).isLt
    omega
  · intro h
    let v : Fin m × Fin d → Fin (H + 2 * R) := fun p =>
      ⟨(u p.1 p.2 + (R : ℤ)).toNat, by have := h p.1 p.2; omega⟩
    refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
    ext i j
    simp only [expandedArray, of_apply, v]
    have := h i j
    omega

theorem expandedGrid_card (m d H R : ℕ) :
    (expandedGrid m d H R).card = (H + 2 * R) ^ (m * d) := by
  have hi : Function.Injective (expandedArray (m := m) (d := d) H R) := by
    intro v w h
    funext ⟨i, j⟩
    have he := congrArg (fun u : Matrix (Fin m) (Fin d) ℤ => u i j) h
    simp only [expandedArray, of_apply, sub_left_inj, Int.ofNat_inj] at he
    exact Fin.ext he
  rw [expandedGrid, card_image_of_injective _ hi, card_univ, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]

theorem expandedGrid_bound (hsize : 4 * m * d * R ≤ H) :
    (expandedGrid m d H R).card ≤ 2 * H ^ (m * d) := by
  rw [expandedGrid_card]
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have hz : m = 0 ∨ d = 0 ∨ R = 0 := by
      simpa [mul_eq_zero, or_assoc] using Nat.eq_zero_of_le_zero hsize
    rcases hz with rfl | rfl | rfl <;> simp
    omega
  · exact Grid.enlargement_factor hH (by rwa [← Nat.mul_assoc])

theorem expandedGrid_size (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hd : d ≤ n ^ 2)
    (hH : (n : ℝ) ^ 1000 ≤ (H : ℝ)) (hR : (R : ℝ) ≤ (H : ℝ) ^ (97 / 100 : ℝ)) :
    4 * m * d * R ≤ H := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith : 4 ≤ n ^ 2)
  have hc : (4 : ℝ) * m * d ≤ (H : ℝ) ^ (3 / 100 : ℝ) := by
    calc
      _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ 2 * (n : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul h4 (by exact_mod_cast hm) (by positivity) (by positivity))
          (by exact_mod_cast hd) (by positivity) (by positivity)
      _ ≤ ((n : ℝ) ^ 1000) ^ (3 / 100 : ℝ) := by
        rw [← pow_add, ← pow_add, ← rpow_natCast_mul (Nat.cast_nonneg _), ← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
      _ ≤ _ := rpow_le_rpow (by positivity) hH (by norm_num)
  have hH₀ : 0 < (H : ℝ) := lt_of_lt_of_le (by positivity) hH
  have h := mul_le_mul hc hR (Nat.cast_nonneg _) (by positivity)
  rw [← rpow_add hH₀, show (3 / 100 : ℝ) + 97 / 100 = 1 by norm_num, rpow_one] at h
  exact_mod_cast h

end SmoothedSDP.Lattice
