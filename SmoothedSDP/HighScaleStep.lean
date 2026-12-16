import SmoothedSDP.HighScaleData
import SmoothedSDP.HighSpace
import SmoothedSDP.HighScaleBounds

/-!
# Updating the two available spaces

The projected integer lifts cost at most log base W of q plus 0.18.
The surviving projections are bounded by the center errors. The update
does not need the grid point to be away from cell boundaries. That
condition enters only in the comparison of two grid centers.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Real Lattice
open scoped RealInnerProductSpace

variable {p d t : ℕ} {H W q budget : ℝ}
  {L : Submodule ℝ (E p)} {a a' c c' : E p}
  {K : Submodule ℝ (E d)} {b g : E d}

theorem hitCenter_step {j : ℕ} (hL : Available W budget L)
    (hHW : H = W ^ (1 / 100 : ℝ)) (hH : 32 ≤ H) (hj : 0 < j)
    (ha : ‖a‖ ≤ 1) (hh : Hit L a H j) :
    HitCenter W H (j : ℝ) budget L a (hitCenter L a H j) := by
  let c := hitCenter L a H j
  have h₁ : 1 ≤ H := by linarith only [hH]
  have hq : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hq₀ : 0 < (j : ℝ) := zero_lt_one.trans_le hq
  obtain ⟨hm,hc,he⟩ := hitCenter_spec hh (zero_lt_one.trans_le h₁) hj
  have hs := hit_size hH hq ha hc
  have hsz : ‖L.starProjection (WithLp.toLp 2 (realVec (hitLift L j c)))‖ ≤
      H ^ 15 * (j : ℝ) := by
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos hq₀, mul_comm]
    have h₂ : 2 ≤ H ^ 15 :=
      (by linarith only [hH] : 2 ≤ H).trans (le_self_pow₀ h₁ (by decide))
    exact mul_le_mul_of_nonneg_right (hs.trans h₂) hq₀.le
  obtain ⟨hsub,ho,hav⟩ := hL.advance hHW hq (hitLift L j c) hsz
  refine ⟨hL,hHW,hH,hq,hm,hs,hc,he,hav,hsub,?_⟩
  have hp := projected_error hsub ho a (j : ℝ)⁻¹
  rw [he, inv_smul_smul₀ hq₀.ne'] at hp
  exact (mul_le_mul_of_nonneg_left hp (pow_nonneg (zero_le_one.trans h₁) _)).trans hc

theorem gridCenter_step (hK : Available W budget K)
    (hHW : H = W ^ (1 / 100 : ℝ)) (hH : 32 ≤ H) (hq : 1 ≤ q)
    (hd : (d : ℝ) ≤ H) (hb : b ∈ K) (hb₁ : ‖b‖ ≤ 1) (α : Fin t) :
    GridCenter W H q budget K b (gridCenter K b (H ^ 14 * q)⁻¹ α) := by
  let k := (H ^ 14 * q)⁻¹
  let g := gridCenter K b k α
  have hm : g ∈ K := gridCenter_mem
  have hc := gridCenter_close hb (centerWidth_pos hH hq) α
  obtain ⟨hs,he,hn⟩ := grid_normal_bounds hH hq hd hb₁ hm hc
  obtain ⟨hsub,ho,hav⟩ := hK.advance hHW hq (gridLift k g) hn
  exact ⟨hm,hs,hc,hav,hsub,(projected_error hsub ho b k).trans he⟩

/-- Two different recorded hit centers have the separation used for recovery. -/
theorem HitCenter.gap (hc : HitCenter W H q budget L a c)
    (hc' : HitCenter W H q budget L a' c') (hne : c ≠ c') :
    H ^ 11 * (H ^ 14 * q)⁻¹ ≤ ‖c - c'‖ := by
  have h₀ := zero_lt_one.trans_le hc.pos
  let z := hitLift L q c - hitLift L q c'
  have he : L.starProjection (WithLp.toLp 2 (realVec z)) = q • c - q • c' := by
    rw [← hc.lift, ← hc'.lift, ← map_sub]
    congr 1
    ext i
    change ((((hitLift L q c i) - hitLift L q c' i : ℤ) : ℝ)) =
      (hitLift L q c i : ℝ) - (hitLift L q c' i : ℝ)
    rw [Int.cast_sub]
  have hz : L.starProjection (WithLp.toLp 2 (realVec z)) ≠ 0 := by
    rw [he, ← smul_sub]
    exact smul_ne_zero h₀.ne' (sub_ne_zero.mpr hne)
  apply scaled_center_gap (by linarith only [hc.large]) h₀
  rw [← he]
  exact hc.initial.spacing hc.scale z hz

private theorem normal_nonzero {x y e : E p} (hH : 32 ≤ H) (hq : 1 ≤ q)
    (he : ⟪x, e⟫ = 1) (hs : ‖e‖ ≤ H ^ 4)
    (ha : ‖x - y‖ ≤ H * (H ^ 14 * q)⁻¹) : y ≠ 0 := by
  intro hz
  rw [hz, sub_zero] at ha
  have h₁ : 1 < H := by linarith only [hH]
  have h₀ := zero_lt_one.trans h₁
  have hlo : 1 ≤ ‖x‖ * ‖e‖ := by simpa only [he,abs_one] using abs_real_inner_le_norm x e
  have hle := hlo.trans (mul_le_mul ha hs (norm_nonneg _) (by positivity))
  have hlt : H ^ 5 < H ^ 14 * q :=
    (pow_lt_pow_right₀ h₁ (by decide : 5 < 14)).trans_le
      (le_mul_of_one_le_right (pow_nonneg h₀.le _) hq)
  rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul,
    show H * H ^ 4 = H ^ 5 by ring] at hle
  exact hlt.not_ge hle

/-- The hit-side normal is nonzero under the pivot normalization. -/
theorem HitCenter.normal_ne (hc : HitCenter W H q budget L a c) {e : E p}
    (he : ⟪a, e⟫ = 1) (hs : ‖e‖ ≤ H ^ 4) :
    L.starProjection (WithLp.toLp 2 (realVec (hitLift L q c))) ≠ 0 := by
  have h₁ : 1 ≤ H := by linarith only [hc.large]
  rw [hc.lift]
  apply smul_ne_zero (zero_lt_one.trans_le hc.pos).ne'
  apply normal_nonzero hc.large hc.pos he hs
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h₁)).trans
    (hc.close.trans (le_mul_of_one_le_left (centerWidth_pos hc.large hc.pos).le h₁))

/-- The rounded grid-side normal is also nonzero, before any safety filtering. -/
theorem GridCenter.normal_ne (hg : GridCenter W H q budget K b g)
    (hH : 32 ≤ H) (hq : 1 ≤ q) (hd : (d : ℝ) ≤ H) {f : E d}
    (hf : ⟪b, f⟫ = 1) (hs : ‖f‖ ≤ H ^ 4) :
    K.starProjection (WithLp.toLp 2 (realVec (gridLift (H ^ 14 * q)⁻¹ g))) ≠ 0 := by
  let k := (H ^ 14 * q)⁻¹
  let v := K.starProjection (WithLp.toLp 2 (realVec (gridLift k g)))
  have hk : 0 < k := centerWidth_pos hH hq
  have h : ‖b - k • v‖ ≤ H * k := by
    refine (norm_sub_le_norm_sub_add_norm_sub b g (k • v)).trans ?_
    exact (add_le_add hg.close (gridLift_close hg.mem hk)).trans
      (by rw [add_halves]; exact mul_le_mul_of_nonneg_right hd hk.le)
  intro hv
  exact normal_nonzero hH hq hf hs h ((congrArg (k • ·) hv).trans (smul_zero _))

end SmoothedSDP.Translation
