import SmoothedSDP.Primitive
import SmoothedSDP.Separation

/-!
# Rounding an orthogonal basis inside a lattice

Scale an orthonormal basis of the kernel, round each vector using a
coordinatewise covering bound, and control the total squared error by
Cauchy–Schwarz. The resulting integer columns span the real kernel and
the induced linear map does not decrease Euclidean lengths.
-/

namespace SmoothedSDP.Lattice

open Matrix Module

variable {p e d : ℕ}

/-- A surjective integral matrix is still surjective over the reals. -/
theorem real_mulVec_surjective (Q : Matrix (Fin e) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) :
    Function.Surjective (Q.map (Int.cast : ℤ → ℝ)).mulVec := by
  obtain ⟨B, hB⟩ := integer_right_inverse Q hQ
  refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨B.map (Int.castRingHom ℝ), ?_⟩
  change Q.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1
  rw [← Matrix.map_mul, hB, Matrix.map_one _ (map_zero _) (map_one _)]

theorem real_kernel_finrank (Q : Matrix (Fin e) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) :
    finrank ℝ (LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).toLin') = p - e := by
  let f := (Q.map (Int.cast : ℤ → ℝ)).toLin'
  have htop : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (real_mulVec_surjective Q hQ)
  have h := f.finrank_range_add_finrank_ker
  rw [htop, finrank_top, finrank_pi, finrank_pi, Fintype.card_fin, Fintype.card_fin] at h
  change finrank ℝ (LinearMap.ker f) = p - e
  omega

/-- Scaled isometry with columns in any real coordinate subspace. -/
private theorem scaled_embedding (L : Submodule ℝ (Fin p → ℝ))
    (hd : finrank ℝ L = d) (s : ℝ) :
    ∃ A : Matrix (Fin p) (Fin d) ℝ, (∀ k, A.col k ∈ L) ∧
      ∀ u : Fin d → ℝ, (∑ i, (A.mulVec u i) ^ 2) = s ^ 2 * ∑ k, (u k) ^ 2 := by
  let E : (Fin p → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm
  let V := L.map E.toLinearMap
  have hV : finrank ℝ V = d := (E.finrank_map_eq L).trans hd
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hV)
  let g : (Fin d → ℝ) →ₗ[ℝ] V :=
    b.repr.symm.toLinearEquiv.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap
  let f := E.symm.toLinearMap.comp (V.subtype.comp g)
  have hf (u : Fin d → ℝ) : f u ∈ L := by
    obtain ⟨x, hx, he⟩ := (g u).property
    change E.symm (g u : EuclideanSpace ℝ (Fin p)) ∈ L
    rw [← he]
    exact (E.symm_apply_apply x).symm ▸ hx
  have hnorm (u : Fin d → ℝ) : (∑ i, (f u i) ^ 2) = ∑ k, (u k) ^ 2 := by
    have h : ‖(g u : EuclideanSpace ℝ (Fin p))‖ ^ 2 =
        ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin d))‖ ^ 2 :=
      congrArg (fun a : ℝ => a ^ 2) (b.repr.symm.norm_map (WithLp.toLp 2 u))
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs] at h
    exact h
  refine ⟨LinearMap.toMatrix' (s • f), ?_, ?_⟩
  · intro k
    rw [← Matrix.mulVec_single_one, LinearMap.toMatrix'_mulVec]
    exact L.smul_mem s (hf _)
  · intro u
    rw [LinearMap.toMatrix'_mulVec, ← hnorm u]
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- A uniform coordinate error bound gives an operator error estimate. -/
private theorem error_estimate (A B : Matrix (Fin p) (Fin d) ℝ)
    {r s : ℝ} (hd : d ≤ p) (hr : 0 ≤ r) (herr : (p : ℝ) ^ 2 * r ^ 2 ≤ (s / 2) ^ 2)
    (h : ∀ i k, |A i k - B i k| ≤ r) (u : Fin d → ℝ) :
    (∑ i, (A.mulVec u i - B.mulVec u i) ^ 2) ≤
      (s / 2) ^ 2 * ∑ k, (u k) ^ 2 := by
  have hn : 0 ≤ ∑ k, (u k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (i : Fin p) : (∑ k, (A i k - B i k) ^ 2) ≤ (p : ℝ) * r ^ 2 := by
    calc
      _ ≤ ∑ _k : Fin d, r ^ 2 := Finset.sum_le_sum fun k _ =>
        sq_le_sq.mpr ((h i k).trans_eq (abs_of_nonneg hr).symm)
      _ = (d : ℝ) * r ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (sq_nonneg _)
  calc
    _ ≤ ∑ _i : Fin p, ((p : ℝ) * r ^ 2) * ∑ k, (u k) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have he : A.mulVec u i - B.mulVec u i = ∑ k, (A i k - B i k) * u k := by
        simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
      rw [he]
      exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right (hrow i) hn)
    _ = (p : ℝ) ^ 2 * r ^ 2 * ∑ k, (u k) ^ 2 := by simp [sq, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right herr hn

private theorem sq_triangle (x y : Fin p → ℝ) :
    (∑ i, (x i) ^ 2) ≤ 2 * (∑ i, (x i - y i) ^ 2) + 2 * ∑ i, (y i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i - 2 * y i)]

/-- The squared operator error bound preserves a lower singular value
of at least one, and also controls the lengths of the columns. -/
private theorem rounded_bounds (A B : Matrix (Fin p) (Fin d) ℝ)
    {r s : ℝ} (hd : d ≤ p) (hr : 0 ≤ r) (hs : 2 ≤ s)
    (herr : (p : ℝ) ^ 2 * r ^ 2 ≤ (s / 2) ^ 2)
    (h : ∀ i k, |A i k - B i k| ≤ r)
    (hA : ∀ u : Fin d → ℝ, (∑ i, (A.mulVec u i) ^ 2) = s ^ 2 * ∑ k, (u k) ^ 2) :
    (∀ k, (∑ i, (B i k) ^ 2) ≤ (2 * s) ^ 2) ∧
    ∀ u : Fin d → ℝ, (∑ k, (u k) ^ 2) ≤ ∑ i, (B.mulVec u i) ^ 2 := by
  have he := error_estimate A B hd hr herr h
  constructor
  · intro k
    let u : Fin d → ℝ := Pi.single k 1
    have hu : (∑ i, (u i) ^ 2) = 1 := by simp [u, Pi.single_apply]
    have ht := sq_triangle (B.mulVec u) (A.mulVec u)
    have hu' := he u
    simp_rw [fun i => sub_sq_comm (B.mulVec u i) (A.mulVec u i)] at ht
    rw [hA, hu] at ht
    rw [hu] at hu'
    have hb : (∑ i, (B.mulVec u i) ^ 2) ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg s]
    simpa only [u, Matrix.mulVec_single_one, Matrix.col_apply] using hb
  · intro u
    have ht := sq_triangle (A.mulVec u) (B.mulVec u)
    rw [hA] at ht
    have hs2 : 4 ≤ s ^ 2 := by nlinarith
    have hpos : 0 ≤ ∑ k, (u k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hl := mul_le_mul_of_nonneg_right hs2 hpos
    linarith [he u]

/-- An expansive linear map into a subspace of matching dimension spans
the subspace. -/
private theorem range_of_expansive (L : Submodule ℝ (Fin p → ℝ))
    (hd : finrank ℝ L = d) (B : Matrix (Fin p) (Fin d) ℝ)
    (hL : LinearMap.range B.toLin' ≤ L)
    (hB : ∀ u : Fin d → ℝ, (∑ k, (u k) ^ 2) ≤ ∑ i, (B.mulVec u i) ^ 2) :
    LinearMap.range B.toLin' = L := by
  have hinj : Function.Injective B.toLin' := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    rw [Matrix.toLin'_apply] at hu
    have hsum : (∑ k, (u k) ^ 2) = 0 := le_antisymm (by simpa [hu] using hB u)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ext k
    exact sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k))
  apply Submodule.eq_of_le_of_finrank_eq hL
  rw [LinearMap.finrank_range_of_inj hinj, finrank_pi, Fintype.card_fin, hd]

/-- Round a scaled orthonormal basis of the real kernel to integral
columns in the same kernel. The resulting columns form a basis over the
reals, with lengths at most `2 * s` and smallest singular value at least one. -/
theorem rounded_kernel_basis (Q : Matrix (Fin e) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) {r s : ℝ}
    (hc : Covers (LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).toLin') r)
    (hr : 0 ≤ r) (hs : 2 ≤ s) (herr : (p : ℝ) ^ 2 * r ^ 2 ≤ (s / 2) ^ 2) :
    ∃ B : Matrix (Fin p) (Fin (p - e)) ℤ, Q * B = 0 ∧
      (∀ k, (∑ i, (B i k : ℝ) ^ 2) ≤ (2 * s) ^ 2) ∧
      (∀ u : Fin (p - e) → ℝ, (∑ k, (u k) ^ 2) ≤
        ∑ i, ((B.map (Int.cast : ℤ → ℝ)).mulVec u i) ^ 2) ∧
      ∀ x ∈ LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).toLin', ∃ u : Fin (p - e) → ℝ,
        (B.map (Int.cast : ℤ → ℝ)).mulVec u = x := by
  let L := LinearMap.ker (Q.map (Int.cast : ℤ → ℝ)).toLin'
  have hd := real_kernel_finrank Q hQ
  obtain ⟨A, hcA, hA⟩ := scaled_embedding L hd s
  choose z hz hz' using fun k => hc (A.col k) (hcA k)
  let B := Matrix.of fun i k => z k i
  let D := B.map (Int.cast : ℤ → ℝ)
  have hQD : Q.map (Int.cast : ℤ → ℝ) * D = 0 := by
    ext i k
    exact congrFun (LinearMap.mem_ker.mp (hz k)) i
  have hQB : Q * B = 0 := by
    have hc' : (Q * B).map (Int.castRingHom ℝ) = 0 := by
      rw [Matrix.map_mul]
      exact hQD
    ext i k
    apply Int.cast_injective (α := ℝ)
    simpa using congrArg (fun M : Matrix (Fin e) (Fin (p - e)) ℝ => M i k) hc'
  obtain ⟨hcol, hexp⟩ := rounded_bounds A D (Nat.sub_le _ _) hr hs herr (fun i k => hz' k i) hA
  refine ⟨B, hQB, hcol, hexp, ?_⟩
  have hL : LinearMap.range D.toLin' ≤ L := by
    apply LinearMap.range_le_ker_iff.mpr
    rw [← Matrix.toLin'_mul, hQD, map_zero]
  have hspan := range_of_expansive L hd D hL hexp
  intro x hx
  exact LinearMap.mem_range.mp (hspan.symm ▸ (show x ∈ L from hx))

end SmoothedSDP.Lattice
