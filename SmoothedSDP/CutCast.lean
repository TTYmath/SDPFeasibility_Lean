import SmoothedSDP.CutCandidate

/-!
# Rational computation of the direction

The nonsingular inverse uses a total field inverse in its adjugate
formula. Thus even at singular trial blocks, casting the output to the
reals agrees with evaluating the formula over the reals.
-/

namespace SmoothedSDP.Cut
open Matrix

variable {J : Type} [Fintype J] [DecidableEq J]

local notation "ρ" => Rat.castHom ℝ

private theorem cast_scalar (q : ℚ) (M : Matrix J J ℚ) :
    (ρ).mapMatrix (q • M) = ρ q • (ρ).mapMatrix M := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

private theorem cast_inv (M : Matrix J J ℚ) :
    (ρ).mapMatrix M⁻¹ = ((ρ).mapMatrix M)⁻¹ := by
  rw [Matrix.inv_def, Matrix.inv_def, Ring.inverse_eq_inv, Ring.inverse_eq_inv, cast_scalar,
    map_inv₀, RingHom.map_adjugate, RingHom.map_det]

private theorem cast_prior (r : J → ℚ) (i : J) :
    (ρ).mapMatrix (prior ℚ r i) = prior ℝ r i := by
  ext j k
  by_cases he : j = k
  · subst k
    by_cases hr : r j < r i <;> simp [prior, hr]
  · simp [prior, he]

private theorem cast_shifted (H : Matrix J J ℚ) (δ : ℚ) :
    (ρ).mapMatrix (shifted H δ) = shifted ((ρ).mapMatrix H) (ρ δ) := by
  rw [shifted, shifted, map_add, cast_scalar, map_one]

private theorem cast_block (H : Matrix J J ℚ) (δ : ℚ) (r : J → ℚ) (i : J) :
    (ρ).mapMatrix (block H δ r i) = block ((ρ).mapMatrix H) (ρ δ) r i := by
  rw [block, block, map_add, map_mul, map_mul, map_sub, map_one, cast_prior, cast_shifted]

omit [Fintype J] [DecidableEq J] in
private theorem cast_sub (x y : J → ℚ) : ρ ∘ (x - y) = ρ ∘ x - ρ ∘ y := by
  funext i
  simp

omit [Fintype J] in
private theorem cast_single (i : J) :
    ρ ∘ Pi.single i (1 : ℚ) = Pi.single i (1 : ℝ) := by
  funext j
  by_cases h : j = i <;> simp [h]

private theorem cast_mulVec (M : Matrix J J ℚ) (x : J → ℚ) :
    ρ ∘ (M *ᵥ x) = (ρ).mapMatrix M *ᵥ (ρ ∘ x) :=
  funext ((ρ).map_mulVec M x)

theorem candidate_cast (H : Matrix J J ℚ) (δ : ℚ) (r : J → ℚ) (i : J) :
    (fun j => ((candidate H δ r i j : ℚ) : ℝ)) =
      candidate (H.map (Rat.cast : ℚ → ℝ)) (δ : ℝ) r i := by
  change ρ ∘ candidate H δ r i = candidate ((ρ).mapMatrix H) (ρ δ) r i
  rw [candidate, candidate, cast_sub, cast_mulVec, cast_mulVec, cast_mulVec,
    cast_single, cast_inv, cast_block, cast_prior, cast_shifted]

omit [DecidableEq J] in
theorem quadratic_cast (H : Matrix J J ℚ) (x : J → ℚ) :
    ((x ⬝ᵥ (H *ᵥ x) : ℚ) : ℝ) =
      (fun j => (x j : ℝ)) ⬝ᵥ (H.map (Rat.cast : ℚ → ℝ) *ᵥ fun j => (x j : ℝ)) := by
  simp [dotProduct, Matrix.mulVec]

end SmoothedSDP.Cut
