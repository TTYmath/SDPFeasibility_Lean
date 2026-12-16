import SmoothedSDP.ExactPair
import SmoothedSDP.ExactTangency
import SmoothedSDP.ExactDerivative
import SmoothedSDP.MacaulayVanish
import SmoothedSDP.MacaulayDet
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! Extract the first nonzero coefficient of the deformation variable.
This gives one nonzero integral equation for every value of t. -/
noncomputable section
namespace SmoothedSDP.Exact
open Polynomial Finset Filter Topology
variable {m : ℕ}

def firstPart (p : Polynomial Duo) := p.coeff p.natTrailingDegree

theorem first_ne {p : Polynomial Duo} (hp : p ≠ 0) : firstPart p ≠ 0 :=
  coeff_natTrailingDegree_ne_zero.mpr hp

theorem first_le (p : Polynomial Duo) : Mass.w (firstPart p) ≤ Mass.w p :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2 ^ p.natTrailingDegree)).trans
    (uni_coeff p _)

private def reduced (p : Polynomial Duo) (t : ℝ) (z : ℝ × ℝ) :=
  ∑ i ∈ p.support, substTU t z.2 (p.coeff i) * z.1 ^ (i - p.natTrailingDegree)

private theorem reduced_cont (p : Polynomial Duo) (t : ℝ) : Continuous (reduced p t) := by
  apply continuous_finsetSum
  intro i _
  exact (((p.coeff i).continuous_eval₂ (substT t)).comp continuous_snd).mul
    (continuous_fst.pow _)

private theorem reduced_zero (p : Polynomial Duo) (hp : p ≠ 0) (t u : ℝ) :
    reduced p t (0,u) = substTU t u (firstPart p) := by
  unfold reduced
  rw [sum_eq_single_of_mem p.natTrailingDegree (mem_support_iff.mpr (first_ne hp))]
  · simp [firstPart]
  · intro i hi hne
    have hlt := lt_of_le_of_ne
      (natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hi)) (Ne.symm hne)
    simp only [zero_pow (Nat.sub_pos_of_lt hlt).ne',mul_zero]

private theorem reduced_root {p : Polynomial Duo} (t u δ : ℝ) (hδ : 0 < δ)
    (h : eval₂ (substTU t u) δ p = 0) : reduced p t (δ,u) = 0 := by
  have he : reduced p t (δ,u) * δ ^ p.natTrailingDegree = eval₂ (substTU t u) δ p := by
    rw [reduced,sum_mul,eval₂_eq_sum,Polynomial.sum_def]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc,← pow_add,Nat.sub_add_cancel
      (natTrailingDegree_le_of_ne_zero (mem_support_iff.mp hi))]
  exact (mul_eq_zero.mp (he.trans h)).resolve_right (by positivity)

theorem first_limit (p : Polynomial Duo) (hp : p ≠ 0) (t g : ℝ)
    (h : ∀ r : ℝ, 0 < r → ∃ δ u : ℝ, 0 < δ ∧ δ < r ∧ |u-g| < r ∧
      eval₂ (substTU t u) δ p = 0) : substTU t g (firstPart p) = 0 := by
  rw [← reduced_zero p hp]
  by_contra hn
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp
    ((reduced_cont p t).continuousAt.eventually (eventually_ne_nhds hn))
  obtain ⟨δ,u,hd,hδ,hu,hp⟩ := h r hr
  have hdist : dist (δ,u) ((0,g) : ℝ × ℝ) < r := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hd] using (max_lt hδ hu)
  exact he hdist (reduced_root t u δ hd hp)

/-- The equation applies at every t, including values where all its
coefficients in u specialize to zero. -/
theorem optimum_root {D : ℕ} (hD : Even (D + 1)) (H : MvPolynomial (Fin m) Duo)
    (hdeg : H.totalDegree ≤ D) (t : ℝ) {g : ℝ} (f : (Fin m → ℝ) → ℝ)
    (hf : Continuous f) (hg : IsGreatest (f '' {x | ‖x‖ ≤ 1}) g)
    (hc : Continuous fun p : ℝ × (Fin m → ℝ) =>
      MvPolynomial.eval₂Hom (substTU t p.1) p.2 H)
    (hi : ∀ u x, ‖x‖ ≤ 1 → u ≤ f x →
      (0 < MvPolynomial.eval₂Hom (substTU t u) x H ↔ ‖x‖ < 1 ∧ u < f x)) :
    substTU t g (firstPart (Macaulay.P D H)) = 0 := by
  apply first_limit _ (Macaulay.P_ne_zero D H)
  intro r hr
  obtain ⟨δ,u,x,hd,hδ,hu,he,hm⟩ := tangency
    (H := fun u x => MvPolynomial.eval₂Hom (substTU t u) x H)
    hf hc (penalty_cont D) (penalty_pos hD) hi hg hr
  exact ⟨δ,u,hd,hδ,hu,Macaulay.P_vanish D H hdeg (substTU t u) δ x he
    (tangency_gradient D H _ δ x hm)⟩

end SmoothedSDP.Exact
