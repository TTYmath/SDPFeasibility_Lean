import Mathlib.Data.Set.Card
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Real.Basic

/-!
# A weighted polynomial root bound

Consider a square system fᵢ(x) = t xᵢ^(Dᵢ) with t nonzero. Assume every
monomial in fᵢ has smaller weight than the pure power xᵢ^(Dᵢ).
On the common roots every monomial reduces to a linear combination of
monomials in the box 0 ≤ dᵢ < Dᵢ. Interpolation on any finite collection
of distinct points gives the cardinality bound. This argument makes no
regularity assumption on the roots of the perturbed system.
-/

noncomputable section
namespace SmoothedSDP.Roots
open MvPolynomial Finset

variable {σ I : Type*} [Fintype σ]
variable {f : σ → MvPolynomial σ ℝ} {a D : σ → ℕ} {t : ℝ} {W : ℕ}

/-- Evaluation vectors of the monomials in the box. -/
def boxEval (D : σ → ℕ) (x : I → σ → ℝ) (k : ∀ i, Fin (D i)) (b : I) : ℝ :=
  ∏ i, x b i ^ (k i).val

private def mon (y : σ → ℝ) (d : σ →₀ ℕ) : ℝ := ∏ i, y i ^ d i

private theorem mon_add (y : σ → ℝ) (d e : σ →₀ ℕ) :
    mon y (d + e) = mon y d * mon y e := by
  simp only [mon, Finsupp.add_apply, pow_add, prod_mul_distrib]

private theorem mon_single (y : σ → ℝ) (i : σ) (k : ℕ) :
    mon y (Finsupp.single i k) = y i ^ k := by
  classical
  unfold mon
  rw [prod_eq_single i]
  · rw [Finsupp.single_eq_same]
  · intro j _ hj
    rw [Finsupp.single_eq_of_ne hj, pow_zero]
  · simp

/-- If d contains xᵢ^(Dᵢ), replace that factor by t⁻¹ fᵢ simultaneously
on every root. Each resulting exponent has strictly smaller weight. -/
private theorem monomial_mem
    (hdeg : ∀ i, ∀ d ∈ (f i).support, Finsupp.weight a d < a i * D i)
    (ht : t ≠ 0) (x : I → σ → ℝ)
    (hroot : ∀ b i, eval (x b) (f i) = t * x b i ^ D i) (d : σ →₀ ℕ) :
    (fun b => mon (x b) d) ∈ Submodule.span ℝ (Set.range (boxEval D x)) := by
  induction d using (measure (fun d : σ →₀ ℕ => Finsupp.weight a d)).wf.induction with
  | h d ih =>
    by_cases inside : ∀ i, d i < D i
    · exact Submodule.subset_span ⟨fun i => ⟨d i, inside i⟩, rfl⟩
    push Not at inside
    obtain ⟨i, hi⟩ := inside
    let r := d - Finsupp.single i (D i)
    have he : r + Finsupp.single i (D i) = d := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr hi)
    have hsmall (e) (he' : e ∈ (f i).support) :
        Finsupp.weight a (r + e) < Finsupp.weight a d := by
      calc
        _ = Finsupp.weight a r + Finsupp.weight a e := map_add _ _ _
        _ < Finsupp.weight a r + a i * D i := Nat.add_lt_add_left (hdeg i e he') _
        _ = Finsupp.weight a (r + Finsupp.single i (D i)) := by
          rw [map_add, Finsupp.weight_single, smul_eq_mul, Nat.mul_comm (D i)]
        _ = _ := by rw [he]
    have hsub : (fun b => mon (x b) d) =
        t⁻¹ • ∑ e ∈ (f i).support, coeff e (f i) • (fun b => mon (x b) (r + e)) := by
      funext b
      rw [Pi.smul_apply, smul_eq_mul, sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mon_add]
      have hexp : mon (x b) d = mon (x b) r * x b i ^ D i := by
        conv_lhs => rw [← he, mon_add, mon_single]
      have hexp' : ∑ e ∈ (f i).support, coeff e (f i) * (mon (x b) r * mon (x b) e) =
          eval (x b) (f i) * mon (x b) r := by
        rw [eval_eq', sum_mul]
        exact sum_congr rfl fun e _ => by unfold mon; ac_rfl
      rw [hexp', hroot b i, ← mul_assoc, inv_mul_cancel_left₀ ht, hexp, mul_comm]
    rw [hsub]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro e he'
    exact Submodule.smul_mem _ _ (ih _ (hsmall e he'))

/-- Evaluation of any polynomial on the roots belongs to the box span. -/
theorem eval_mem_box
    (hdeg : ∀ i, ∀ d ∈ (f i).support, Finsupp.weight a d < a i * D i)
    (ht : t ≠ 0) (x : I → σ → ℝ)
    (hroot : ∀ b i, eval (x b) (f i) = t * x b i ^ D i) (g : MvPolynomial σ ℝ) :
    (fun b => eval (x b) g) ∈ Submodule.span ℝ (Set.range (boxEval D x)) := by
  have heq : (fun b => eval (x b) g) =
      ∑ d ∈ g.support, coeff d g • (fun b => mon (x b) d) := by
    funext b
    simp only [eval_eq', sum_apply, Pi.smul_apply, smul_eq_mul, mon]
  rw [heq]
  exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (monomial_mem hdeg ht x hroot d)

omit [Fintype σ] in
/-- Finite multivariate interpolation by separating each pair of inputs
with a single coordinate. This also handles zero variables or zero points. -/
theorem interpolate [Finite I] (x : I → σ → ℝ) (hx : Function.Injective x) (v : I → ℝ) :
    ∃ g : MvPolynomial σ ℝ, ∀ b, eval (x b) g = v b := by
  classical
  letI := Fintype.ofFinite I
  have aux (b c : I) : ∃ g : MvPolynomial σ ℝ,
      eval (x b) g = 1 ∧ (b ≠ c → eval (x c) g = 0) := by
    by_cases he : b = c
    · exact ⟨1, map_one _, fun h => (h he).elim⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hx.ne he)
    refine ⟨(X i - C (x c i)) * C ((x b i - x c i)⁻¹), ?_, ?_⟩
    · simp [mul_inv_cancel₀ (sub_ne_zero.mpr hi)]
    · simp
  choose g hg using aux
  refine ⟨∑ b, C (v b) * ∏ c, g b c, ?_⟩
  intro b
  rw [map_sum, sum_eq_single b]
  · rw [map_mul, eval_C, map_prod, prod_eq_one (fun c _ => (hg b c).1), mul_one]
  · intro c _ hc
    rw [map_mul, map_prod, prod_eq_zero (mem_univ b) ((hg c b).2 hc), mul_zero]
  · simp

variable [Fintype I]

/-- The pure-power weights may vary from one equation to the next. -/
theorem root_bound_of_support
    (hdeg : ∀ i, ∀ d ∈ (f i).support, Finsupp.weight a d < a i * D i)
    (ht : t ≠ 0) (x : I → σ → ℝ) (hx : Function.Injective x)
    (hroot : ∀ b i, eval (x b) (f i) = t * x b i ^ D i) :
    Fintype.card I ≤ ∏ i, D i := by
  classical
  have htop : Submodule.span ℝ (Set.range (boxEval D x)) = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨g, hg⟩ := interpolate x hx v
    exact (funext hg) ▸ eval_mem_box hdeg ht x hroot g
  have h := finrank_range_le_card (R := ℝ) (boxEval D x)
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (boxEval D x))) ≤ _ at h
  rw [htop, finrank_top, Module.finrank_pi] at h
  simpa only [Fintype.card_pi, Fintype.card_fin] using h

/-- Every finite family of distinct real roots of the perturbed system
has cardinality at most the product of the pure powers. -/
theorem weighted_root_bound
    (hweight : ∀ i, a i * D i = W)
    (hdeg : ∀ i, weightedTotalDegree a (f i) < W)
    (ht : t ≠ 0) (x : I → σ → ℝ) (hx : Function.Injective x)
    (hroot : ∀ b i, eval (x b) (f i) = t * x b i ^ D i) :
    Fintype.card I ≤ ∏ i, D i := by
  apply root_bound_of_support (a := a) _ ht x hx hroot
  intro i d hd
  rw [hweight]
  exact (le_weightedTotalDegree _ hd).trans_lt (hdeg i)

/-- Finset formulation for applying the bound to a finite collection of
roots obtained from regular roots by the implicit function theorem. -/
theorem weighted_finset_bound
    (hweight : ∀ i, a i * D i = W)
    (hdeg : ∀ i, weightedTotalDegree a (f i) < W)
    (ht : t ≠ 0) (T : Finset (σ → ℝ))
    (hroot : ∀ x ∈ T, ∀ i, eval x (f i) = t * x i ^ D i) :
    T.card ≤ ∏ i, D i := by
  simpa using weighted_root_bound hweight hdeg ht (fun x : T => x.val) Subtype.val_injective
    (fun x => hroot x.val x.property)

/-- Pass from a uniform bound on all finite subsets to a bound on the
entire set, explicitly ruling out an infinite set of roots. -/
theorem finite_ncard_of_finset_bound {α : Type*} {s : Set α} {N : ℕ}
    (h : ∀ S : Finset α, (↑S : Set α) ⊆ s → S.card ≤ N) :
    s.Finite ∧ s.ncard ≤ N := by
  have hfin : s.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    exact Nat.not_succ_le_self N (hcard.symm.le.trans (h S hS))
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card s hfin]
  exact h _ (by simp)

/-- All common real roots of the pure-power perturbation. -/
def perturbedRoots (f : σ → MvPolynomial σ ℝ) (D : σ → ℕ) (t : ℝ) : Set (σ → ℝ) :=
  {x | ∀ i, eval x (f i) = t * x i ^ D i}

/-- The perturbed system has finitely many real roots, including all
singular roots. Each distinct point is counted once. -/
theorem weighted_perturbed_finite
    (hweight : ∀ i, a i * D i = W) (hdeg : ∀ i, weightedTotalDegree a (f i) < W)
    (ht : t ≠ 0) :
    (perturbedRoots f D t).Finite ∧ (perturbedRoots f D t).ncard ≤ ∏ i, D i := by
  refine finite_ncard_of_finset_bound fun S hs => ?_
  exact weighted_finset_bound hweight hdeg ht S (fun _ hx => hs hx)

end SmoothedSDP.Roots
