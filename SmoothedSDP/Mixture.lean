import SmoothedSDP.Candidates
import Mathlib.Data.Fintype.Perm

/-!
# Common distribution for the independent rows in Lemma 10

A draw consists of a uniform label j, a row drawn from the prescribed
law w j, and an independent uniform mesh index. The comparison with the
original product law uses all permutations of the labels.
-/

noncomputable section
namespace SmoothedSDP.Multi

open Finset

variable {Ω : Type} [Fintype Ω] {J M : ℕ}

/-- The last coordinate a represents the mesh point 2 + a / M. -/
abbrev Draw (J M : ℕ) (Ω : Type) := Fin J × Ω × Fin (M + 1)

/-- One independent draw under the common law. -/
def mix (w : Fin J → Ω → ℝ) {M : ℕ} (z : Draw J M Ω) : ℝ :=
  w z.1 z.2.1 / ((M : ℝ) + 1) / J

omit [Fintype Ω] in
theorem mix_nonneg (w : Fin J → Ω → ℝ) (hw : ∀ j z, 0 ≤ w j z)
    (z : Draw J M Ω) : 0 ≤ mix w z :=
  div_nonneg (div_nonneg (hw _ _) (by positivity)) (by positivity)

open Classical in
/-- Conditional averaging over the threshold mesh, the row, and the label. -/
theorem mass_mix (w : Fin J → Ω → ℝ) (P : Draw J M Ω → Prop) :
    mass (mix w) P =
      (∑ j, ∑ z, w j z * prob (univ.filter fun a : Fin (M + 1) => P (j, z, a))) / J := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, sum_div]
  refine sum_congr rfl fun z _ => ?_
  unfold prob
  rw [← sum_boole, sum_div, mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : P (j, z, a) <;> simp [mix, h, div_eq_mul_inv]

theorem mix_sum (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hsum : ∀ j, ∑ z, w j z = 1) :
    ∑ z : Draw J M Ω, mix w z = 1 := by
  have h := mass_mix w (fun _ : Draw J M Ω => True)
  simpa [mass, prob, hsum, div_self (by positivity : (J : ℝ) ≠ 0),
    div_self (by positivity : (M : ℝ) + 1 ≠ 0)] using h

/-- A bound for each original law, even after allowing arbitrary mesh
indices, is valid for one fresh draw from the common law. -/
theorem mass_mix_le (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z)
    (P : Draw J M Ω → Prop) (p : ℝ)
    (h : ∀ j, mass (w j) (fun z => ∃ t, P (j, z, t)) ≤ p) :
    mass (mix w) P ≤ p := by
  classical
  rw [mass_mix, div_le_iff₀ (by positivity), mul_comm p,
    show (J : ℝ) * p = ∑ _ : Fin J, p by simp]
  refine sum_le_sum fun j _ => le_trans ?_ (h j)
  unfold mass
  refine sum_le_sum fun z _ => ?_
  by_cases hz : ∃ a, P (j, z, a)
  · rw [if_pos hz]
    apply mul_le_of_le_one_right (hw j z)
    unfold prob
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (card_filter_le _ _).trans_eq (card_univ)
  · rw [if_neg hz]
    push Not at hz
    simp [hz, prob]

open Classical in
/-- A conditional bound with a uniform additive allowance survives averaging. -/
theorem mass_mix_add (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z)
    (hsum : ∀ j, ∑ z, w j z = 1) (P Q : Draw J M Ω → Prop) (p : ℝ)
    (h : ∀ j z, prob (univ.filter fun a : Fin (M + 1) => P (j, z, a)) ≤
      prob (univ.filter fun a : Fin (M + 1) => Q (j, z, a)) + p) :
    mass (mix w) P ≤ mass (mix w) Q + p := by
  rw [mass_mix, mass_mix]
  refine le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun j _ => sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (h j z) (hw j z)) (by positivity)) ?_
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, add_div]
  rw [mul_div_cancel_left₀ _ (by positivity : (J : ℝ) ≠ 0)]

/-- A test accepting at most one threshold for each fixed label and row. -/
theorem mass_mix_mesh (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z)
    (hsum : ∀ j, ∑ z, w j z = 1) (P : Draw J M Ω → Prop)
    (h : ∀ j z t t', P (j, z, t) → P (j, z, t') → t = t') :
    mass (mix w) P ≤ 1 / ((M : ℝ) + 1) := by
  classical
  have hz : mass (mix w) (fun _ : Draw J M Ω => False) = 0 := by simp [mass]
  rw [← zero_add (1 / _), ← hz]
  apply mass_mix_add w hJ hw hsum
  intro j z
  have hc : (univ.filter fun a : Fin (M + 1) => P (j, z, a)).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => h j z a b (mem_filter.mp ha).2 (mem_filter.mp hb).2
  simp only [prob, Fintype.card_fin, Nat.cast_add, Nat.cast_one, filter_false,
    card_empty, Nat.cast_zero, zero_div, zero_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- The upper-test bound in (multi-tests) for a residual R already divided
by the radius. The second term is the mass of failing the lower test. -/
theorem mass_mix_upper (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z)
    (hsum : ∀ j, ∑ z, w j z = 1) (R : Fin J → Ω → ℝ)
    {c p : ℝ} (hM : 0 < M) (hgap : 2 * c < 1 / (M : ℝ)) (hp : 1 / ((M : ℝ) + 1) ≤ p) :
    mass (mix w) (fun y : Draw J M Ω => R y.1 y.2.1 ≤ 2 + y.2.2.val / (M : ℝ) + c) ≤
      mass (mix w) (fun y : Draw J M Ω => R y.1 y.2.1 < 2 + y.2.2.val / (M : ℝ) - c) + p := by
  apply mass_mix_add w hJ hw hsum
  intro j z
  have hu := mesh_prob (r := R j z) hM hgap hp
  refine le_trans ?_ (hu.trans ?_)
  · apply le_of_eq
    apply congrArg prob
    exact filter_congr (fun _ _ => Iff.rfl)
  · apply add_le_add_left
    apply le_of_eq
    apply congrArg prob
    exact filter_congr (fun _ _ => Iff.rfl)

/-- The event with all labels distinct. Each realization of the original
rows has a separate image for every permutation and mesh-index tuple. -/
private def permuteDraws
    (a : (Fin J → Ω) × Equiv.Perm (Fin J) × (Fin J → Fin (M + 1))) :
    Fin J → Draw J M Ω :=
  fun i => (a.2.1 i, a.1 (a.2.1 i), a.2.2 i)

omit [Fintype Ω] in
private theorem permuteDraws_injective :
    Function.Injective (permuteDraws (J := J) (M := M) (Ω := Ω)) := by
  rintro ⟨x, σ, t⟩ ⟨y, τ, u⟩ h
  have hs : σ = τ := by
    apply Equiv.ext
    intro i
    exact congrArg Prod.fst (congrFun h i)
  subst τ
  have hx : x = y := by
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    exact congrArg (fun a => a.2.1) (congrFun h i)
  have ht : t = u := by
    funext i
    exact congrArg (fun a => a.2.2) (congrFun h i)
  rw [hx, ht]

omit [Fintype Ω] in
private theorem permuteDraws_weight (w : Fin J → Ω → ℝ)
    (x : Fin J → Ω) (σ : Equiv.Perm (Fin J)) (t : Fin J → Fin (M + 1)) :
    joint (fun _ : Fin J => mix (M := M) w) (permuteDraws (x, σ, t)) =
      joint w x / ((M : ℝ) + 1) ^ J / (J : ℝ) ^ J := by
  unfold joint
  simp only [permuteDraws, mix, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [Equiv.prod_comp σ (fun j => w j (x j))]

/-- The exact permutation factor J! / J^J in the common-law reduction. -/
theorem common_law_factor (w : Fin J → Ω → ℝ) (hw : ∀ j z, 0 ≤ w j z)
    (E : (Fin J → Ω) → Prop) (P : (Fin J → Draw J M Ω) → Prop)
    (h : ∀ x, E x → ∀ (σ : Equiv.Perm (Fin J)) (t : Fin J → Fin (M + 1)),
      P (fun i => (σ i, x (σ i), t i))) :
    (J.factorial : ℝ) / (J : ℝ) ^ J * mass (joint w) E ≤
      mass (joint (fun _ : Fin J => mix (M := M) w)) P := by
  classical
  let g (y : Fin J → Draw J M Ω) :=
    if P y then joint (fun _ : Fin J => mix (M := M) w) y else 0
  have hg (y) : 0 ≤ g y := by
    unfold g
    split
    · exact prod_nonneg (fun _ _ => mix_nonneg w hw _)
    · exact le_rfl
  let A := (Fin J → Ω) × Equiv.Perm (Fin J) × (Fin J → Fin (M + 1))
  let f (a : A) :=
    (if E a.1 then joint w a.1 else 0) / ((M : ℝ) + 1) ^ J / (J : ℝ) ^ J
  have hle (a : A) : f a ≤ g (permuteDraws a) := by
    rcases a with ⟨x, σ, t⟩
    by_cases hx : E x
    · have hp : P (permuteDraws (x, σ, t)) := h x hx σ t
      simp only [f, g, if_pos hx, if_pos hp, permuteDraws_weight, le_refl]
    · simpa only [f, if_neg hx, zero_div] using hg (permuteDraws (x, σ, t))
  have hsum : ∑ a : A, f a =
      (J.factorial : ℝ) / (J : ℝ) ^ J * mass (joint w) E := by
    unfold A f mass
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    dsimp only
    by_cases hx : E x
    case neg => simp [hx]
    simp only [if_pos hx]
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_one]
    rw [mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ (by positivity), ← mul_div_assoc,
      div_mul_eq_mul_div]
  rw [← hsum]
  refine (sum_le_sum (fun a _ => hle a)).trans ?_
  rw [← sum_image (g := permuteDraws) (f := g) (permuteDraws_injective.injOn)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hg y

/-- Replacing the original independent rows by independent draws from
the common law costs at most exp(J). Normalization of the row weights
is unnecessary for this comparison. -/
theorem common_law (w : Fin J → Ω → ℝ) (hJ : 0 < J) (hw : ∀ j z, 0 ≤ w j z)
    (E : (Fin J → Ω) → Prop) (P : (Fin J → Draw J M Ω) → Prop)
    (h : ∀ x, E x → ∀ (σ : Equiv.Perm (Fin J)) (t : Fin J → Fin (M + 1)),
      P (fun i => (σ i, x (σ i), t i))) :
    mass (joint w) E ≤
      Real.exp (J : ℝ) * mass (joint (fun _ : Fin J => mix (M := M) w)) P := by
  have hp := common_law_factor w hw E P h
  have hf : 0 < (J.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hratio := Real.pow_div_factorial_le_exp (J : ℝ) (by positivity) J
  have hmass : 0 ≤ mass (joint w) E := by
    unfold mass
    refine sum_nonneg fun x _ => ?_
    split
    · exact prod_nonneg fun _ _ => hw _ _
    · exact le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left hmass
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact (div_le_iff₀ hf).mp hratio

end SmoothedSDP.Multi
