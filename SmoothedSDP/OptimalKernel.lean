import SmoothedSDP.Profile
import SmoothedSDP.Completion
import SmoothedSDP.Minkowski
import SmoothedSDP.Schur

/-!
# Short vectors orthogonal to an optimal approximation

A rational subspace L inside the kernel of an optimal row matrix Q
has a primitive quotient B. Complete Q inside B by rows T. The Gram
determinant ratio controls the image of the kernel under T. Minkowski's
theorem gives a nonzero integer image of a short real vector there.
The integer section of the completion then contradicts separation.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Real
variable {p e j h : ℕ} {W r t : ℝ} {v : Fin p → ℝ}

abbrev toReal {I : Type} (Q : Matrix I (Fin p) ℤ) := Q.map (Int.cast : ℤ → ℝ)

theorem gram_cast {I : Type} [Fintype I] [DecidableEq I] (Q : Matrix I (Fin p) ℤ) :
    ((Q * Qᵀ).det : ℝ) = (toReal Q * (toReal Q)ᵀ).det := by
  change Int.castRingHom ℝ (Q * Qᵀ).det = _
  rw [RingHom.map_det]
  change ((Q * Qᵀ).map (Int.castRingHom ℝ)).det = _
  rw [Matrix.map_mul]
  rfl

theorem height_sq {Q : Matrix (Fin e) (Fin p) ℤ} (hQ : Function.Surjective Q.mulVec) :
    height Q ^ 2 = (toReal Q * (toReal Q)ᵀ).det := by
  rw [← gram_cast, height, Real.sq_sqrt]
  exact_mod_cast zero_le_one.trans (gram_det_ge_one Q hQ)

/-- Comparison of the costs of a minimizing subspace and a larger one. -/
theorem optimal_height {Q : Matrix (Fin e) (Fin p) ℤ} {B : Matrix (Fin j) (Fin p) ℤ}
    (hW : 1 < W) (hQ : Admissible Q v r)
    (ho : profile W v r = logb W (height Q) + 3 / 100 * (e : ℝ))
    (hB : Function.Surjective B.mulVec)
    (hker : ∀ x, toReal B *ᵥ x = 0 → toReal Q *ᵥ x = 0)
    (hd : e + h = j) :
    height Q ≤ height B * (W ^ (3 / 100 : ℝ)) ^ h := by
  have ha : Admissible B v r := by
    obtain ⟨_, x, hx, hx'⟩ := hQ
    exact ⟨hB, x, hx, fun a h => hx' a (hker a h)⟩
  have hb := profile_le hW ha
  have hd' : (j : ℝ) = (e : ℝ) + h := by exact_mod_cast hd.symm
  rw [ho, hd'] at hb
  have hh : logb W (height Q) ≤ logb W (height B) + 3 / 100 * (h : ℝ) := by
    linarith only [hb]
  have hw := zero_lt_one.trans hW
  have h1 := rpow_le_rpow_of_exponent_le hW.le hh
  rwa [rpow_logb hw hW.ne' (zero_lt_one.trans_le (one_le_height hQ.1)), rpow_add hw,
    rpow_logb hw hW.ne' (zero_lt_one.trans_le (one_le_height hB)), rpow_mul_natCast hw.le] at h1

private theorem extra_image
    (Q : Matrix (Fin e) (Fin p) ℤ) (T : Matrix (Fin h) (Fin p) ℤ)
    (hQ : Function.Surjective Q.mulVec) (hh : 0 < h)
    {a : ℝ} (ha : 0 < a) (ht : (p : ℝ) * a < t)
    (hr : height Q ^ 2 ≤ ((Q.fromRows T * (Q.fromRows T)ᵀ).det : ℝ) * a ^ (2 * h)) :
    ∃ y : Fin p → ℝ, toReal Q *ᵥ y = 0 ∧ (∑ i, (y i) ^ 2) ≤ (p : ℝ) * t ^ 2 ∧
      ∃ z : Fin h → ℤ, z ≠ 0 ∧ toReal T *ᵥ y = realVec z := by
  have ht' := lt_of_le_of_lt (by positivity : 0 ≤ (p : ℝ) * a) ht
  have hg : 0 < height Q ^ 2 := pow_pos (zero_lt_one.trans_le (one_le_height hQ)) _
  obtain ⟨A, hd, hproj⟩ := schur_projection (toReal Q) (toReal T) ((height_sq hQ) ▸ hg)
  have hc : toReal (Q.fromRows T) = (toReal Q).fromRows (toReal T) := fromRows_map ..
  rw [gram_cast, hc, hd, ← height_sq hQ, mul_assoc] at hr
  have hu : 1 ≤ (A * Aᵀ).det * a ^ (2 * h) :=
    le_of_mul_le_mul_left (by rw [mul_one]; exact hr) hg
  have hb : ((p : ℝ) / t) ^ (2 * h) < (A * Aᵀ).det := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ a ^ (2 * h))
    rw [← mul_pow]
    apply lt_of_lt_of_le _ hu
    exact pow_lt_one₀ (by positivity)
      (by rw [div_mul_eq_mul_div, div_lt_one ht']; exact ht) (by positivity)
  obtain ⟨x, hx, z, hz, he⟩ := minkowski_small hh A ht' hb
  obtain ⟨y, hy, hty, hnorm⟩ := hproj x
  exact ⟨y, hy, hnorm.trans hx, z, hz, hty.trans he⟩

/-- A separated subspace inside the optimal kernel is the whole kernel. -/
theorem optimal_cover {Q : Matrix (Fin e) (Fin p) ℤ}
    (hW : 1 < W) (hQ : Admissible Q v r)
    (ho : profile W v r = logb W (height Q) + 3 / 100 * (e : ℝ))
    (ht : (p : ℝ) * W ^ (3 / 100 : ℝ) < t) :
    Covers (LinearMap.ker (toReal Q).toLin') (p * (((p : ℝ) + 1) * t) / 2) := by
  let V := LinearMap.ker (toReal Q).toLin'
  have hw := zero_lt_one.trans hW
  have ha : 0 < W ^ (3 / 100 : ℝ) := by positivity
  have ht₀ := lt_of_le_of_lt (by positivity : 0 ≤ (p : ℝ) * W ^ (3 / 100 : ℝ)) ht
  obtain ⟨L, hl, hr, hc, hs⟩ :=
    cover_separate V (by positivity : 0 ≤ ((p : ℝ) + 1) * t)
  obtain ⟨j, B, hB, hk⟩ := primitive_quotient L hr
  have hker (x) (hx : toReal B *ᵥ x = 0) : toReal Q *ᵥ x = 0 := hl ((hk x).mp hx)
  obtain ⟨h, hd, T, hsur, hdet, heq⟩ := completion Q B hQ.1 hB hker
  suffices hzero : h = 0 by
    subst h
    have he : V ≤ L := by
      intro x hx
      apply (hk x).mp
      apply (heq x).mp
      rw [fromRows_map, fromRows_mulVec]
      funext i
      cases i with
      | inl i => exact congrFun (show toReal Q *ᵥ x = 0 from hx) i
      | inr i => exact Fin.elim0 i
    rwa [show L = V from le_antisymm hl he] at hc
  by_contra hn
  have hh := optimal_height hW hQ ho hB hker hd
  have hsq := pow_le_pow_left₀ (zero_le_one.trans (one_le_height hQ.1)) hh 2
  rw [mul_pow, height_sq hB, ← gram_cast, ← hdet, ← pow_mul, Nat.mul_comm h 2] at hsq
  obtain ⟨y, hy, hbound, z, hz, he⟩ :=
    extra_image Q T hQ.1 (Nat.pos_of_ne_zero hn) ha ht hsq
  obtain ⟨u, hu⟩ := hsur (Sum.elim 0 z)
  rw [fromRows_mulVec] at hu
  have h1 : Q *ᵥ u = 0 := funext fun i => congrFun hu (.inl i)
  have h2 : T *ᵥ u = z := funext fun i => congrFun hu (.inr i)
  have hqu : toReal Q *ᵥ realVec u = 0 := by rw [toReal, realVec_mul, h1, realVec_zero]
  have htu : toReal T *ᵥ realVec u = realVec z := by rw [toReal, realVec_mul, h2]
  have hu' : realVec u - y ∈ L := by
    apply (hk _).mp
    apply (heq _).mp
    rw [fromRows_map, fromRows_mulVec, mulVec_sub, mulVec_sub, hqu, htu, hy, he]
    ext i
    cases i <;> simp
  have huL : realVec u ∈ L := by
    refine hs u hqu _ hu' (fun i => ?_)
    rw [Pi.sub_apply, sub_sub_cancel]
    refine abs_le_of_sq_le_sq ((single_le_sum (f := fun i => (y i) ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans (hbound.trans ?_)) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) p]) (sq_nonneg t)
  have he' := (heq _).mpr ((hk _).mpr huL)
  rw [fromRows_map, fromRows_mulVec, htu] at he'
  exact hz (realVec_inj ((show realVec z = 0 from funext fun i => congrFun he' (.inr i)).trans
    realVec_zero.symm))

end SmoothedSDP.Lattice
