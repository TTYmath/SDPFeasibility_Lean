import Mathlib.LinearAlgebra.Matrix.DotProduct
import SmoothedSDP.HighSeparate
import SmoothedSDP.HighSpaceBase

/-!
# Covering from a lower bound for integral functionals

Apply the two alternatives in a primitive quotient of the available
space by a maximal covered subspace. The first alternative would enlarge
that subspace. The second contradicts the bound for projected integers.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Lattice Matrix Finset Submodule
open scoped RealInnerProductSpace
variable {p e h : ℕ} {L : Submodule ℝ (E p)} {a : E p} {R S W budget : ℝ}

theorem proj_pair (v : E p) {w : E p} (hw : w ∈ L) :
    ⟪L.starProjection v,w⟫ = ⟪v,w⟫ := by
  have h := Submodule.starProjection_inner_eq_zero v w hw
  rw [inner_sub_left,sub_eq_zero] at h
  exact h.symm

/-- Each nonzero projected integer is large on some point of the slab. -/
def PolarGap (L : Submodule ℝ (E p)) (a : E p) (R S : ℝ) : Prop :=
  ∀ z : Fin p → ℤ, (∀ x ∈ slab L a R S, |⟪L.starProjection (eu z),x⟫| ≤ 2 * p) →
    L.starProjection (eu z) = 0

private theorem lift_integer (Q : Matrix (Fin e) (Fin p) ℤ)
    (T : Matrix (Fin h) (Fin p) ℤ) (hsur : Function.Surjective (Q.fromRows T).mulVec)
    (z : Fin h → ℤ) : ∃ u : Fin p → ℤ, toReal Q *ᵥ realVec u = 0 ∧
      toReal T *ᵥ realVec u = realVec z := by
  obtain ⟨u,hu⟩ := hsur (Sum.elim 0 z)
  rw [fromRows_mulVec] at hu
  have h₁ : Q *ᵥ u = 0 := funext fun i => congrFun hu (.inl i)
  have h₂ : T *ᵥ u = z := funext fun i => congrFun hu (.inr i)
  exact ⟨u,by rw [toReal,realVec_mul,h₁,realVec_zero],by rw [toReal,realVec_mul,h₂]⟩

private theorem integral_projection (Q : Matrix (Fin e) (Fin p) ℤ)
    (T : Matrix (Fin h) (Fin p) ℤ) (hsur : Function.Surjective (Q.fromRows T).mulVec)
    (hL : ∀ x : Fin p → ℝ, toReal Q *ᵥ x = 0 ↔ WithLp.toLp 2 x ∈ L)
    (hh : 0 < h) (hg : PolarGap L a R S) (hR : 0 < R) (hS : 0 < S) :
    ∃ y ∈ slab L a (h*R) (h*S), ∃ z : Fin h → ℤ, z ≠ 0 ∧ toReal T *ᵥ y.ofLp = realVec z := by
  let A := (toReal T).toLin'.comp (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap
  have hA (b : Fin h → ℤ) : ∃ x ∈ L, A x = realVec b := by
    obtain ⟨u,hu,ht⟩ := lift_integer Q T hsur b
    exact ⟨eu u,(hL _).mp hu,ht⟩
  apply (polar_alternative (a := a) A hh hR hS hA).resolve_right
  rintro ⟨z,hz,hz'⟩
  let v := Tᵀ *ᵥ z
  have heq (x : E p) (hx : x ∈ L) :
      ⟪L.starProjection (eu v),x⟫ = realVec z ⬝ᵥ A x := by
    rw [proj_pair _ hx,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]
    change realVec v ⬝ᵥ x.ofLp = realVec z ⬝ᵥ (toReal T *ᵥ x.ofLp)
    rw [← realVec_mul, dotProduct_mulVec,← mulVec_transpose]
    rfl
  have hp : (h : ℝ) ≤ p := by
    have hh' := rows_le_cols T (fun z => by
      obtain ⟨u,hu⟩ := hsur (Sum.elim 0 z)
      rw [fromRows_mulVec] at hu
      exact ⟨u,funext fun i => congrFun hu (.inr i)⟩)
    exact_mod_cast hh'
  have hv := hg v fun x hx => by
    rw [heq x hx.1]
    exact (hz' x hx).trans (by gcongr)
  obtain ⟨x,hx,he⟩ := hA z
  have h := heq x hx
  rw [hv,inner_zero_left,he] at h
  exact hz (realVec_inj ((dotProduct_self_eq_zero.mp h.symm).trans realVec_zero.symm))

/-- Polynomial transference for the Euclidean ball with one strip. -/
theorem slab_transfer (hl : Available W budget L)
    (hR : 0 < R) (hS : 0 < S) (hg : PolarGap L a R S)
    (x : E p) (hx : x ∈ L) :
    ∃ z : Fin p → ℤ, eu z ∈ L ∧ ‖x - eu z‖ ≤ (p : ℝ)^2 * R ∧
      |⟪a,x - eu z⟫| ≤ (p : ℝ)^2 * S := by
  obtain ⟨e,Q,hQ,hL⟩ := hl.kernel
  let V := LinearMap.ker (toReal Q).toLin'
  obtain ⟨U,hu,hr,hc,hs⟩ := slab_separate V a
    (mul_nonneg (Nat.cast_nonneg p) hR.le) (mul_nonneg (Nat.cast_nonneg p) hS.le)
  obtain ⟨j,B,hB,hk⟩ := primitive_quotient U hr
  have hker (x) (hx : toReal B *ᵥ x = 0) : toReal Q *ᵥ x = 0 := hu ((hk x).mp hx)
  obtain ⟨h,_,T,hsur,_,heq⟩ := completion Q B hQ hB hker
  have hu' (b : Fin p → ℝ) (hq : toReal Q *ᵥ b = 0) (ht : toReal T *ᵥ b = 0) : b ∈ U := by
    apply (hk b).mp
    apply (heq b).mp
    rw [fromRows_map,fromRows_mulVec]
    exact funext fun i => by cases i with
      | inl i => exact congrFun hq i
      | inr i => exact congrFun ht i
  have hzero : h = 0 := by
    by_contra hn
    obtain ⟨y,⟨hy,hy₁,hy₂⟩,z,hz,he⟩ := integral_projection Q T hsur hL
      (Nat.pos_of_ne_zero hn) hg hR hS
    obtain ⟨u,hqu,htu⟩ := lift_integer Q T hsur z
    have hyq : toReal Q *ᵥ y.ofLp = 0 := (hL _).mpr hy
    have hdiff : realVec u - y.ofLp ∈ U :=
      hu' _ (by rw [mulVec_sub,hqu,hyq,sub_zero]) (by rw [mulVec_sub,htu,he,sub_self])
    have hp : (h : ℝ) ≤ p := by
      have hh' := rows_le_cols T (fun z => by
        obtain ⟨u,hu⟩ := hsur (Sum.elim 0 z)
        rw [fromRows_mulVec] at hu
        exact ⟨u,funext fun i => congrFun hu (.inr i)⟩)
      exact_mod_cast hh'
    have hid : eu u - coordLift (realVec u - y.ofLp) = y := by
      rw [map_sub]
      exact sub_sub_cancel _ _
    have huU : realVec u ∈ U := hs u hqu _ hdiff
      (by rw [hid]; exact hy₁.trans (by gcongr)) (by rw [hid]; exact hy₂.trans (by gcongr))
    have he' := (heq _).mpr ((hk _).mpr huU)
    rw [fromRows_map,fromRows_mulVec,htu] at he'
    exact hz (realVec_inj ((show realVec z = 0 from funext fun i =>
      congrFun he' (.inr i)).trans realVec_zero.symm))
  subst h
  have hx' : x.ofLp ∈ U := hu' _ ((hL _).mpr hx) (funext fun i => Fin.elim0 i)
  obtain ⟨z,hz,h₁,h₂⟩ := hc _ hx'
  rw [sq, mul_assoc,mul_assoc]
  exact ⟨z,(hL _).mp (hu hz),h₁,h₂⟩

end SmoothedSDP.Translation
