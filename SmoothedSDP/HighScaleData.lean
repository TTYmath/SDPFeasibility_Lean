import SmoothedSDP.HighScaleCenter
import SmoothedSDP.HighSpaceMin

/-!
# Deterministic next spaces of a translation step

Both updates depend on the recorded centers and the previous space,
with no dependence on the unrecorded representative or digit.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Lattice Real
open scoped RealInnerProductSpace

variable {p d : ℕ}

def hitNext (W : ℝ) (L : Submodule ℝ (E p)) (q : ℝ) (c : E p) :=
  nextSpace W L (hitLift L q c)

def gridNext (W : ℝ) (K : Submodule ℝ (E d)) (k : ℝ) (g : E d) :=
  nextSpace W K (gridLift k g)

structure HitCenter (W H q budget : ℝ) (L : Submodule ℝ (E p)) (a c : E p) : Prop where
  initial : Available W budget L
  scale : H = W ^ (1 / 100 : ℝ)
  large : 32 ≤ H
  pos : 1 ≤ q
  mem : c ∈ L
  size : ‖c‖ ≤ 2
  close : H ^ 11 * ‖a - c‖ ≤ (H ^ 14 * q)⁻¹
  lift : L.starProjection (WithLp.toLp 2 (realVec (hitLift L q c))) = q • c
  avail : Available W (budget + logb W q + 18 / 100) (hitNext W L q c)
  sub : hitNext W L q c ≤ L
  small : H ^ 11 * ‖(hitNext W L q c).starProjection a‖ ≤ (H ^ 14 * q)⁻¹

structure GridCenter (W H q budget : ℝ) (K : Submodule ℝ (E d)) (b g : E d) : Prop where
  mem : g ∈ K
  size : ‖g‖ ≤ 2
  close : ‖b - g‖ ≤ d * (H ^ 14 * q)⁻¹ / 2
  avail : Available W (budget + logb W q + 18 / 100) (gridNext W K (H ^ 14 * q)⁻¹ g)
  sub : gridNext W K (H ^ 14 * q)⁻¹ g ≤ K
  small : ‖(gridNext W K (H ^ 14 * q)⁻¹ g).starProjection b‖ ≤ d * (H ^ 14 * q)⁻¹

variable {L L' : Submodule ℝ (E p)} {H W q k budget : ℝ}
  {a c : E p} {K : Submodule ℝ (E d)} {b g : E d}

/-- Restricting to a space perpendicular to the lift bounds the next
projection by the approximation error of the center. -/
theorem projected_error {u : E p} (hsub : L' ≤ L) (hu : ∀ y ∈ L', ⟪u, y⟫ = 0)
    (a : E p) (t : ℝ) :
    ‖L'.starProjection a‖ ≤ ‖a - t • L.starProjection u‖ := by
  have hm : L.starProjection u ∈ L'ᗮ := by
    apply (L'.mem_orthogonal' _).mpr
    intro x hx
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hsub hx)]
    exact hu x hx
  have hz : L'.starProjection (L.starProjection u) = 0 := by
    change L.starProjection u ∈ L'.starProjection.ker
    rw [Submodule.ker_starProjection]
    exact hm
  have h := L'.norm_starProjection_apply_le (a - t • L.starProjection u)
  rw [map_sub, map_smul, hz, smul_zero, sub_zero] at h
  exact h

theorem centerWidth_pos (hH : 32 ≤ H) (hq : 1 ≤ q) : 0 < (H ^ 14 * q)⁻¹ :=
  inv_pos.mpr (mul_pos (pow_pos (by linarith only [hH]) _) (zero_lt_one.trans_le hq))

theorem centerWidth_le (hH : 32 ≤ H) (hq : 1 ≤ q) : H * (H ^ 14 * q)⁻¹ ≤ 1 := by
  have h₁ : 1 ≤ H := by linarith only [hH]
  have h₀ := zero_lt_one.trans_le h₁
  rw [← div_eq_mul_inv, div_le_one (mul_pos (pow_pos h₀ _) (zero_lt_one.trans_le hq))]
  exact (le_self_pow₀ h₁ (by decide : 14 ≠ 0)).trans
    (le_mul_of_one_le_right (pow_nonneg h₀.le _) hq)

theorem hit_size (hH : 32 ≤ H) (hq : 1 ≤ q) (ha : ‖a‖ ≤ 1)
    (hc : H ^ 11 * ‖a - c‖ ≤ (H ^ 14 * q)⁻¹) :
    ‖c‖ ≤ 2 := by
  have h₁ : 1 ≤ H := by linarith only [hH]
  have hk := centerWidth_pos hH hq
  have hd : ‖a - c‖ ≤ 1 := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h₁)).trans
    (hc.trans ((le_mul_of_one_le_left hk.le h₁).trans (centerWidth_le hH hq)))
  rw [norm_sub_rev] at hd
  exact (norm_le_norm_sub_add c a).trans (by linarith only [hd,ha])

theorem grid_normal_bounds (hH : 32 ≤ H) (hq : 1 ≤ q) (hd : (d : ℝ) ≤ H)
    (hb : ‖b‖ ≤ 1) (hg : g ∈ K) (hc : ‖b - g‖ ≤ d * (H ^ 14 * q)⁻¹ / 2) :
    let k := (H ^ 14 * q)⁻¹
    let v := K.starProjection (WithLp.toLp 2 (realVec (gridLift k g)))
    ‖g‖ ≤ 2 ∧ ‖b - k • v‖ ≤ d * k ∧ ‖v‖ ≤ H ^ 15 * q := by
  intro k v
  have hk : 0 < k := centerWidth_pos hH hq
  have h₁ : (d : ℝ) * k ≤ 1 :=
    (mul_le_mul_of_nonneg_right hd hk.le).trans (centerWidth_le hH hq)
  have hs : ‖g‖ ≤ 2 := by
    rw [norm_sub_rev] at hc
    exact (norm_le_norm_sub_add g b).trans (by linarith only [hb,hc,h₁])
  have hclose : ‖b - k • v‖ ≤ d * k := by
    refine (norm_sub_le_norm_sub_add_norm_sub b g (k • v)).trans ?_
    exact (add_le_add hc (gridLift_close hg hk)).trans_eq (by ring)
  refine ⟨hs,hclose,?_⟩
  have har : k * ‖v‖ ≤ 2 := by
    rw [← Real.norm_of_nonneg hk.le, ← norm_smul]
    have ht := norm_le_norm_sub_add (k • v) b
    rw [norm_sub_rev] at ht
    linarith only [hclose,hb,h₁,ht]
  have hp : 0 < H ^ 14 * q := inv_pos.mp hk
  change (H ^ 14 * q)⁻¹ * ‖v‖ ≤ 2 at har
  rw [inv_mul_eq_div, div_le_iff₀ hp] at har
  exact har.trans ((mul_le_mul_of_nonneg_right (by linarith only [hH] : 2 ≤ H) hp.le).trans_eq
    (by ring))

end SmoothedSDP.Translation
