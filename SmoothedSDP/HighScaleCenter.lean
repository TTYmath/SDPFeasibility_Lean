import SmoothedSDP.HighScale
import SmoothedSDP.HighShift

/-!
# Centers of the two projected lattices in Appendix C

A qualifying multiple determines a nearby projected integer point. The
other side uses shifted ambient cubes and then orthogonal projection.
Projection preserves the inner product in the grid inequalities and
can only decrease the two norms. Rounding the projected center produces
a normal determined entirely by that center and the scale.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Finset Real Lattice
open scoped RealInnerProductSpace

variable {p d t : ℕ} {H q k : ℝ} {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {a c c' : E p} {b b' g g' : E d} {α : Fin t}

open Classical in
/-- The center recorded on the side where a multiple hits the lattice. -/
def hitCenter (L : Submodule ℝ (E p)) (a : E p) (H : ℝ) (j : ℕ) : E p :=
  if hh : Hit L a H j then
    (j : ℝ)⁻¹ • L.starProjection (WithLp.toLp 2 (realVec hh.choose))
  else 0

open Classical in
/-- Pick a canonical integer lift using only L, q and the recorded center. -/
def hitLift (L : Submodule ℝ (E p)) (q : ℝ) (c : E p) : Fin p → ℤ :=
  if h : ∃ z, L.starProjection (WithLp.toLp 2 (realVec z)) = q • c then h.choose else 0

theorem scaled_center_close (hH : 0 < H) (hq : 0 < q)
    (hh : ‖q • a - q • c‖ ≤ (H ^ 25)⁻¹) :
    H ^ 11 * ‖a - c‖ ≤ (H ^ 14 * q)⁻¹ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hq,
    ← one_div, le_div_iff₀ (pow_pos hH _)] at hh
  rw [← one_div, le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (show H ^ 11 * ‖a - c‖ * (H ^ 14 * q) =
    q * ‖a - c‖ * H ^ 25 by ring)) hh

theorem scaled_center_gap (hH : 0 < H) (hq : 0 < q)
    (h : (H ^ 3)⁻¹ ≤ ‖q • c - q • c'‖) :
    H ^ 11 * (H ^ 14 * q)⁻¹ ≤ ‖c - c'‖ := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hq, ← one_div,
    div_le_iff₀ (pow_pos hH _)] at h
  rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  exact (le_mul_of_one_le_right (pow_nonneg hH.le 11) h).trans_eq (by ring)

theorem hitCenter_spec {j : ℕ} (hh : Hit L a H j) (hH : 0 < H) (hj : 0 < j) :
    let c := hitCenter L a H j
    c ∈ L ∧ H ^ 11 * ‖a - c‖ ≤ (H ^ 14 * j)⁻¹ ∧
    L.starProjection (WithLp.toLp 2 (realVec (hitLift L j c))) = (j : ℝ) • c := by
  intro c
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have he : (j : ℝ) • c = L.starProjection (WithLp.toLp 2 (realVec hh.choose)) := by
    rw [show c = hitCenter L a H j from rfl, hitCenter, dif_pos hh, smul_inv_smul₀ hj'.ne']
  refine ⟨?_, scaled_center_close hH hj' ?_, ?_⟩
  · rw [show c = hitCenter L a H j from rfl, hitCenter, dif_pos hh]
    exact L.smul_mem _ (L.starProjection_apply_mem _)
  · rw [he]
    exact hh.choose_spec
  · have hex : ∃ z, L.starProjection (WithLp.toLp 2 (realVec z)) = (j : ℝ) • c :=
      ⟨_,he.symm⟩
    rw [hitLift, dif_pos hex]
    exact hex.choose_spec

/-- Project the center of the ambient cell onto the available space. -/
def gridCenter (K : Submodule ℝ (E d)) (b : E d) (k : ℝ) (α : Fin t) : E d :=
  K.starProjection (WithLp.toLp 2 (fun i => shiftCenter α k (b i)))

def gridLift (k : ℝ) (g : E d) : Fin d → ℤ := fun i => round (g i / k)

theorem gridCenter_mem : gridCenter K b k α ∈ K := K.starProjection_apply_mem _

private theorem projection_close (hb : b ∈ K) (hk : 0 < k)
    (h : ∀ i, |b i - g i| ≤ k / 2) :
    ‖b - K.starProjection g‖ ≤ d * k / 2 := by
  have hp := K.norm_starProjection_apply_le (b - g)
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hb] at hp
  refine hp.trans ?_
  rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, PiLp.sub_apply]
  refine (sum_sq_le_sq_sum_of_nonneg (fun i _ => abs_nonneg _)).trans ?_
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by simp [mul_div_assoc])

private theorem shift_close (hk : 0 < k) (x : ℝ) (α : Fin t) :
    |x - shiftCenter α k x| ≤ k / 2 := by
  let u := (α.val : ℝ) / t
  let j := ⌊x / k - u⌋
  have hlo : (j : ℝ) ≤ x / k - u := Int.floor_le _
  have hhi : x / k - u < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hh : |x / k - ((j : ℝ) + u + 1 / 2)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩
  have hm := mul_le_mul_of_nonneg_left hh hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, mul_sub, mul_div_cancel₀ _ hk.ne'] at hm
  exact hm.trans_eq (by ring)

theorem gridCenter_close (hb : b ∈ K) (hk : 0 < k) (α : Fin t) :
    ‖b - gridCenter K b k α‖ ≤ d * k / 2 :=
  projection_close hb hk (fun i => shift_close hk (b i) α)

theorem gridLift_close (hg : g ∈ K) (hk : 0 < k) :
    ‖g - k • K.starProjection (WithLp.toLp 2 (realVec (gridLift k g)))‖ ≤ d * k / 2 := by
  rw [← map_smul]
  refine projection_close hg hk ?_
  intro i
  have hm := mul_le_mul_of_nonneg_left (abs_sub_round (g i / k)) hk.le
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk, mul_sub, mul_div_cancel₀ _ hk.ne'] at hm
  exact hm.trans_eq (by ring)

theorem Grid.project (hg : Grid H k b b' g g') (hb : b ∈ K) (hb' : b' ∈ K) (hk : 0 ≤ k) :
    Grid H k b b' (K.starProjection g) (K.starProjection g') := by
  have hd := Submodule.starProjection_eq_self_iff.mpr (K.sub_mem hb hb')
  unfold Grid
  rw [← map_sub, ← Submodule.inner_starProjection_left_eq_right, hd]
  refine ⟨(mul_le_mul_of_nonneg_left (K.norm_starProjection_apply_le _) hk).trans hg.1,
    fun h => hg.2.1 (fun e => h (congrArg K.starProjection e)), ?_⟩
  have hh := K.norm_starProjection_apply_le ((b - b') - (g - g'))
  rw [map_sub, hd] at hh
  exact hh.trans hg.2.2

theorem gridCenter_grid (hb : b ∈ K) (hb' : b' ∈ K) (hH : 0 < H) (hk : 0 < k)
    (hd : (d : ℝ) ≤ H) (h : ∀ i, ShiftSafe H⁻¹ (b i / k) α)
    (h' : ∀ i, ShiftSafe H⁻¹ (b' i / k) α) :
    Grid H k b b' (gridCenter K b k α) (gridCenter K b' k α) :=
  (grid_of_shift hH hk (by simpa using hd) h h').project hb hb' hk.le

end SmoothedSDP.Translation
