import SmoothedSDP.HighTransfer
import SmoothedSDP.HighSpace

/-!
# The least scale forces a lower bound for every integral functional

Test the functional first on a multiple of the pivot. Its integral
value j there has absolute value less than q. Subtracting the pivot
component gives the approximation bound on l − j a.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Matrix Lattice
open scoped RealInnerProductSpace
variable {p q : ℕ} {H W M budget : ℝ} {L : Submodule ℝ (E p)} {a l e : E p}

private theorem pivot_near (hH : 32 ≤ H) (hp : 0 < p) (hq : 0 < q)
    (he : e ∈ L) (ha : a ∈ L) (hae : ⟪a, e⟫ = 1) (han : ‖a‖ ≤ 1)
    (hen : 2 * p * (1 + ‖e‖) ≤ H ^ 4) (hl : l ∈ L)
    (hb : ∀ x ∈ slab L a (H ^ 29) (H ^ 31 / q), |⟪l, x⟫| ≤ 2 * p) :
    |⟪l,e⟫| < (q : ℝ) ∧ ‖l - ⟪l,e⟫ • a‖ ≤ (H^25)⁻¹ := by
  have h₀ : 0 < H := by linarith
  have h₁ : 1 ≤ H := by linarith
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq₁ : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hp' : 2 * (p : ℝ) ≤ H ^ 4 := by nlinarith [norm_nonneg e]
  constructor
  · let t := H ^ 25 / (q:ℝ)
    have ht : 0 < t := by unfold t; positivity
    have hc : t • e ∈ slab L a (H ^ 29) (H ^ 31 / q) := by
      refine ⟨L.smul_mem _ he,?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        have hu : t ≤ H ^ 25 := div_le_self (by positivity) hq₁
        have hv : ‖e‖ ≤ H ^ 4 := by nlinarith [norm_nonneg e]
        exact (mul_le_mul hu hv (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [real_inner_smul_right,hae,mul_one,abs_of_pos ht]
        exact div_le_div_of_nonneg_right (pow_le_pow_right₀ h₁ (by decide)) (by positivity)
    specialize hb _ hc
    rw [real_inner_smul_right,abs_mul,abs_of_pos ht] at hb
    apply lt_of_mul_lt_mul_left _ ht.le
    rw [show t * (q:ℝ) = H^25 by unfold t; field_simp]
    exact hb.trans_lt (hp'.trans_lt (pow_lt_pow_right₀ (by linarith : 1 < H) (by decide)))
  · let u := l - ⟪l,e⟫ • a
    change ‖u‖ ≤ _
    by_cases hu : u = 0
    · rw [hu,norm_zero]; positivity
    have hu' := norm_pos_iff.mpr hu
    let t := 2 * p * H ^ 25 / ‖u‖
    have ht : 0 < t := by unfold t; positivity
    have hc : t • (u - ⟪a,u⟫ • e) ∈ slab L a (H ^ 29) (H ^ 31 / q) := by
      have hm : u ∈ L := L.sub_mem hl (L.smul_mem _ ha)
      refine ⟨L.smul_mem _ (L.sub_mem hm (L.smul_mem _ he)),?_,?_⟩
      · have hle : |⟪a,u⟫| ≤ ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left hu'.le han)
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
        calc
          _ ≤ t * (‖u‖ + ‖⟪a,u⟫ • e‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le
          _ ≤ t * (‖u‖ + ‖u‖ * ‖e‖) := by rw [norm_smul,Real.norm_eq_abs]; gcongr
          _ = 2 * p * (1 + ‖e‖) * H^25 := by unfold t; field_simp
          _ ≤ H^4 * H^25 := by gcongr
          _ = _ := by ring
      · rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,hae,mul_one,
          sub_self,mul_zero,abs_zero]
        positivity
    have hpair : ⟪l,u - ⟪a,u⟫ • e⟫ = ‖u‖^2 := by
      rw [inner_sub_right,real_inner_smul_right,← real_inner_self_eq_norm_sq]
      conv_rhs => lhs; change l - ⟪l,e⟫ • a
      rw [inner_sub_left,real_inner_smul_left,mul_comm ⟪a,u⟫]
    specialize hb _ hc
    rw [real_inner_smul_right,hpair,abs_of_pos (by positivity : 0 < t * ‖u‖ ^ 2)] at hb
    rw [show t * ‖u‖ ^ 2 = 2 * (p : ℝ) * (‖u‖ * H^25) by unfold t; field_simp]
      at hb
    rw [← one_div,le_div_iff₀ (by positivity)]
    exact le_of_mul_le_mul_left (by simpa using hb) (by positivity : 0 < 2 * (p:ℝ))

theorem least_polar (hL : Available W budget L) (hW : H = W ^ (1 / 100 : ℝ))
    (hH : 32 ≤ H) (hp : 0 < p) (hq : 0 < q)
    (he : e ∈ L) (hei : ∃ z, e = eu z) (ha : a ∈ L) (hae : ⟪a, e⟫ = 1) (han : ‖a‖ ≤ 1)
    (hen : 2 * p * (1 + ‖e‖) ≤ H ^ 4)
    (hmin : ∀ j : ℕ, 0 < j → j < q → ¬ Hit L a H j) :
    PolarGap L a (H ^ 29) (H ^ 31 / q) := by
  intro z hz
  let l := L.starProjection (eu z)
  obtain ⟨hj,hc⟩ := pivot_near hH hp hq he ha hae han hen (L.starProjection_apply_mem _) hz
  obtain ⟨v,rfl⟩ := hei
  let j : ℤ := v ⬝ᵥ z
  have heq : ⟪l,eu v⟫ = (j:ℝ) := by
    rw [show l = _ from rfl,proj_pair _ he,EuclideanSpace.inner_eq_star_dotProduct]
    simp [j,eu,realVec,dotProduct]
  change |⟪l,eu v⟫| < (q:ℝ) at hj
  change ‖l - ⟪l,eu v⟫ • a‖ ≤ _ at hc
  rw [heq] at hj hc
  by_cases hj₀ : j = 0
  · rw [hj₀,Int.cast_zero,zero_smul,sub_zero] at hc
    by_contra hn
    have hu := hL.spacing hW z hn
    have hpow := pow_lt_pow_right₀ (by linarith : 1 < H) (by decide : 3 < 25)
    exact (one_div_lt_one_div_of_lt (by positivity) hpow).not_ge
      (by simpa only [one_div] using hu.trans hc)
  have hn : j.natAbs < q := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  apply False.elim
  apply hmin _ (Int.natAbs_pos.mpr hj₀) hn
  rw [← norm_neg,neg_sub] at hc
  rcases le_total 0 j with hj'|hj'
  · refine ⟨z,?_⟩
    rw [show (j.natAbs : ℝ) = (j:ℝ) by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg hj']]
    exact hc
  · refine ⟨-z,?_⟩
    have hv : eu (-z) = -eu z := by ext; simp
    change ‖(j.natAbs:ℝ) • a - L.starProjection (eu (-z))‖ ≤ _
    rw [show (j.natAbs : ℝ) = -(j:ℝ) by
      rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos hj',Int.cast_neg],
      hv,map_neg,neg_smul,← neg_sub',norm_neg]
    exact hc

end SmoothedSDP.Translation
