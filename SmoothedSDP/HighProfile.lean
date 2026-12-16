import SmoothedSDP.HighInduction
import SmoothedSDP.HighArray
import SmoothedSDP.AfterVector

/-!
# Appendix C on the original perturbation grid

The counting argument gives the stronger exponent −ξm/2. The last
theorem specializes it to the first row of Lemma 5.
-/
noncomputable section
namespace SmoothedSDP
open Contact Lattice Matrix Finset Translation

variable {n m N ℓ K : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

theorem high_profile_half (w : Contacts hA h₀ b dual N ℓ) (hc : Cross w)
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hw : (n : ℝ) ^ 10000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 < ξ) (hx' : ξ ≤ 18 / 100) :
    prob (part (badGrid hA h₀ b dual N ℓ)
      fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 2) := by
  classical
  let G := badGrid hA h₀ b dual N ℓ
  let S := G.attach.filter fun U => high (directions (w U)) ((2 : ℝ)^ℓ) ξ n N m
  let base := fun U : ↥G => digitArray U.val
  let x := fun U : ↥G => WithLp.toLp 2 (w U).x
  let y := fun U : ↥G => WithLp.toLp 2 (matrixCoords (w U).Y)
  have hi : Function.Injective base := (digitArray_injective n m ℓ).comp Subtype.val_injective
  have hb (U : ↥G) (i j) :
      0 ≤ base U i j ∧ base U i j < ((2 ^ ℓ : ℕ) : ℤ) := by
    simpa using digitArray_bounds U.val i j
  have hp : PairBounds base S x y (contactRadius n N) := by
    intro u _ v _
    constructor
    · rw [← neg_le_neg_iff,← LinearMap.neg_apply,← LinearMap.neg_apply,
        ← matrixEval_neg,neg_sub,neg_neg,matrixEval_apply]
      exact array_pair hc u v
    · rw [matrixEval_apply]
      exact array_pair hc v u
  have hd : triangleDim n ≤ n ^ 2 := widths_le hm true
  have hd₀ : 0 < triangleDim n := Fintype.card_pos
  have hw' : (n : ℝ) ^ 10000 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by simpa using hw
  have hhigh (U) (hu : U ∈ S) :
      high (directions (w U)) (((2 ^ ℓ : ℕ)) : ℝ) ξ n N m := by
    push_cast
    exact (mem_filter.mp hu).2
  have hu := array_density hi hb hn (NeZero.pos m) hd₀ hm hd hmN hℓ hw' hp
    (fun u h => hhigh u h false) (fun u h => hhigh u h true)
    (mul_pos hx (Nat.cast_pos.mpr (NeZero.pos m)))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hx' (by positivity))
  change ((S.image Subtype.val).card : ℝ) / Fintype.card (Perturbation n m ℓ) ≤ _
  rw [card_image_of_injective _ Subtype.val_injective,card_perturbation]
  push_cast at hu ⊢
  exact hu

/-- The first row of Lemma 5, with the manuscript's exponent. -/
theorem high_profile (w : Contacts hA h₀ b dual N ℓ) (hc : Cross w)
    (hn : 3 ≤ n) (hm : m ≤ n ^ 2) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hw : (n : ℝ) ^ 10000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 < ξ) (hx' : ξ ≤ 18 / 100) :
    HighBound w ξ := by
  exact (high_profile_half w hc hn hm hmN hℓ hw hx hx').trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (by linarith only [mul_nonneg hx.le (Nat.cast_nonneg (α := ℝ) m)]))

theorem Thresholds.high (t : Thresholds B K sufficient) (hB : 200000 ≤ B)
    (hdim : m < n * (n + 1) / 2) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ)
    (w : Contacts hA h₀ b dual N ℓ) (hc : Cross w) : HighBound w t.ξ := by
  obtain ⟨hn,_,hm,hw⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  exact high_profile w hc hn hm hmN hℓ ((pow_le_pow_right₀
    (by exact_mod_cast (show 1 ≤ n by omega) : (1:ℝ) ≤ n)
    (by decide : 10000 ≤ 1093225)).trans hw) t.pos (by linarith [t.small])

end SmoothedSDP
