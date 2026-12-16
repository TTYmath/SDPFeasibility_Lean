import SmoothedSDP.DualExact

/-!
# Tensor-product Lagrange interpolation over the rationals

Every node contributes its value times a product of univariate cardinal
polynomials. Each variable has degree at most n. This coordinatewise bound
is enough for exact reconstruction on the product grid, even when the
expanded summands have larger total degree.
-/

noncomputable section
namespace SmoothedSDP.DualGrid
open MvPolynomial Finset

variable {σ : Type} {n : ℕ}

def node (y : σ → Fin (n + 1)) (i : σ) : ℚ := (y i).val

/-- The factor associated with variable i and its specified node u. -/
def factor (i : σ) (u : Fin (n + 1)) : MvPolynomial σ ℚ :=
  ∏ v ∈ univ.erase u, C (((u.val : ℚ) - v.val)⁻¹) * (X i - C (v.val : ℚ))

theorem eval_factor (y : σ → Fin (n + 1)) (i : σ) (u : Fin (n + 1)) :
    eval (node y) (factor i u) = if y i = u then 1 else 0 := by
  rw [factor, map_prod]
  split
  next h =>
    refine prod_eq_one fun v hv => ?_
    have hne : (u.val : ℚ) ≠ v.val := by
      intro he
      exact (mem_erase.mp hv).1 (Fin.ext (Nat.cast_injective he.symm))
    rw [map_mul, map_sub, eval_C, eval_X, eval_C, node, h, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  next h =>
    refine prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) ?_
    rw [map_mul, map_sub, eval_X, eval_C, eval_C, node, sub_self, mul_zero]

theorem factor_degree [DecidableEq σ] (i j : σ) (u : Fin (n + 1)) :
    degreeOf i (factor j u) ≤ if i = j then n else 0 := by
  refine (degreeOf_prod_le _ _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ univ.erase u, if i = j then 1 else 0 := by
      refine sum_le_sum fun v _ => (degreeOf_C_mul_le _ _ _).trans
        ((degreeOf_sub_le _ _ _).trans ?_)
      rw [degreeOf_X, degreeOf_C, max_eq_left (Nat.zero_le _)]
    _ = _ := by simp [card_erase_of_mem]

variable [Fintype σ] [DecidableEq σ]

/-- Explicit rational reconstruction from a table of sample values. -/
def tensor (f : (σ → Fin (n + 1)) → ℚ) : MvPolynomial σ ℚ :=
  ∑ y, C (f y) * ∏ i, factor i (y i)

theorem eval_tensor (f : (σ → Fin (n + 1)) → ℚ) (y : σ → Fin (n + 1)) :
    eval (node y) (tensor f) = f y := by
  rw [tensor, map_sum, sum_eq_single y]
  · simp [eval_factor]
  · intro z _ hz
    obtain ⟨i,hi⟩ : ∃ i, y i ≠ z i := by
      by_contra! he
      exact hz (funext he).symm
    rw [map_mul, map_prod, prod_eq_zero (mem_univ i) (by rw [eval_factor, if_neg hi]), mul_zero]
  · simp

theorem tensor_degree (f : (σ → Fin (n + 1)) → ℚ) (i : σ) : degreeOf i (tensor f) ≤ n := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun y _ =>
    (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_))
  exact (sum_le_sum (fun j _ => factor_degree i j (y j))).trans_eq (by simp)

/-- Coordinatewise degree n, without a restriction on the total degree,
suffices for the tensor formula. -/
theorem tensor_reconstruct (f : (σ → Fin (n + 1)) → ℚ) (P : MvPolynomial σ ℚ)
    (hP : ∀ i, degreeOf i P ≤ n) (he : ∀ y, eval (node y) P = f y) :
    tensor f = P := by
  let v := fun t : Fin (n + 1) => (t.val : ℚ)
  have hinj : Function.Injective v := Nat.cast_injective.comp Fin.val_injective
  let G := univ.image v
  have hcard : G.card = n + 1 := by
    rw [show G = univ.image v from rfl, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_zero_at_prod_finset (tensor f - P) (fun _ => G)
  · intro i
    rw [hcard]
    exact Nat.lt_succ_of_le ((degreeOf_sub_le _ _ _).trans (max_le (tensor_degree f i) (hP i)))
  · intro x hx
    choose y hy using fun i => (show ∃ t, v t = x i from
      let ⟨t, _, ht⟩ := mem_image.mp (hx i)
      ⟨t, ht⟩)
    rw [← show node y = x from funext hy, map_sub, eval_tensor, he, sub_self]

end SmoothedSDP.DualGrid
