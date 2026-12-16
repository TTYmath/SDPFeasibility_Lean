import SmoothedSDP.BoxFamily

/-!
# Describing rational tests with a box of ordinary parameters

Index the distinguished and ordinary coordinates by disjoint summands.
The distinguished constraints and their denominator depend only on the
first summand. Multiplying coefficients by individual ordinary variables
increases only the ordinary degree.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset MvPolynomial Multi

variable {B I Ω : Type} {e n L J b d D : ℕ}

namespace BoxDescription

private def block (E : (Fin e ⊕ B) ≃ Fin d) : Finset (Fin d) :=
  univ.image (fun i => E (.inl i))

private theorem block_mem (E : (Fin e ⊕ B) ≃ Fin d) (i : Fin e) :
    E (.inl i) ∈ block E := mem_image.mpr ⟨i, mem_univ _, rfl⟩

private theorem degree_left (E : (Fin e ⊕ B) ≃ Fin d)
    {p : MvPolynomial (Fin e) ℝ} (hp : p.totalDegree ≤ D) :
    degreeBound (block E) D 0 (rename (fun i => E (.inl i)) p) := by
  intro a ha
  have h := (le_totalDegree ha).trans ((totalDegree_rename_le _ _).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  refine ⟨(sum_le_sum_of_subset (subset_univ _)).trans h, ?_⟩
  have hi : Function.Injective (fun i : Fin e => E (.inl i)) :=
    E.injective.comp Sum.inl_injective
  rw [support_rename_of_injective hi] at ha
  obtain ⟨c, _, rfl⟩ := mem_image.mp ha
  apply le_of_eq
  refine sum_eq_zero fun j hj => Finsupp.mapDomain_notin_range c j ?_
  rintro ⟨l, rfl⟩
  exact (mem_compl.mp hj) (block_mem E l)

private theorem degree_right (E : (Fin e ⊕ B) ≃ Fin d) (j : B) :
    degreeBound (block E) 0 1 (X (E (.inr j))) := by
  have hj : E (.inr j) ∉ block E := by simp [block]
  intro a ha
  rw [support_X, mem_singleton] at ha
  subst a
  simp [Finsupp.single_apply, hj]

private def coord {G : I → MvPolynomial (Fin e) ℝ} {h : ℝ} {R : B → ℝ}
    (E : (Fin e ⊕ B) ≃ Fin d) (p : BoxParam G h R) : Fin d → ℝ :=
  Sum.elim p.val.1 p.val.2 ∘ E.symm

private theorem coord_left {G : I → MvPolynomial (Fin e) ℝ} {h : ℝ} {R : B → ℝ}
    (E : (Fin e ⊕ B) ≃ Fin d) (p : BoxParam G h R) :
    coord E p ∘ (fun i => E (.inl i)) = p.val.1 := by
  funext i
  simp [coord]

private theorem coord_right {G : I → MvPolynomial (Fin e) ℝ} {h : ℝ} {R : B → ℝ}
    (E : (Fin e ⊕ B) ≃ Fin d) (p : BoxParam G h R) (j : B) :
    coord E p (E (.inr j)) = p.val.2 j := by simp [coord]

private theorem coord_inj (E : (Fin e ⊕ B) ≃ Fin d)
    (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ) :
    Function.Injective (coord (G := G) (h := h) (R := R) E) := by
  intro p q hpq
  apply Subtype.ext
  apply Prod.ext
  · rw [← coord_left E p, hpq, coord_left]
  · funext j
    rw [← coord_right E p, hpq, coord_right]

private def side {σ : Type} (i : σ) (r : ℝ) (upper : Bool) : MvPolynomial σ ℝ :=
  if upper then X i - C r else C (-r) - X i

private theorem side_iff {σ : Type} (x : σ → ℝ) (i : σ) (r : ℝ) :
    (∀ u, eval x (side i r u) ≤ 0) ↔ |x i| ≤ r := by
  simp only [Bool.forall_bool, side, Bool.false_eq_true, if_false, if_true, map_sub,
    eval_X, eval_C, sub_nonpos, abs_le]

private def leftPoly (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) :
    I ⊕ Fin e × Bool → MvPolynomial (Fin e) ℝ :=
  Sum.elim G (fun p => side p.1 h p.2)

private theorem left_degree (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ)
    (hD : ∀ _ : Fin e, 1 ≤ D) (hg : ∀ i, (G i).totalDegree ≤ D) :
    ∀ i, (leftPoly G h i).totalDegree ≤ D := by
  rintro (i | ⟨a, u⟩)
  · exact hg i
  · have hx : (X a : MvPolynomial (Fin e) ℝ).totalDegree ≤ D := by simpa using hD a
    cases u
    · exact (totalDegree_sub _ _).trans (max_le (by simp) hx)
    · exact (totalDegree_sub _ _).trans (max_le hx (by simp))

private theorem continuous_eval (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : Fin d → ℝ => eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (continuous_apply i)

variable [Fintype I] [Fintype B]

private abbrev leftCount (I : Type) [Fintype I] (e : ℕ) := Fintype.card (I ⊕ Fin e × Bool)
private abbrev rightCount (B : Type) [Fintype B] := Fintype.card (B × Bool)

private def tests (E : (Fin e ⊕ B) ≃ Fin d)
    (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ) :
    Fin (leftCount I e) ⊕ Fin (rightCount B) → MvPolynomial (Fin d) ℝ :=
  Sum.elim
    (fun i => rename (fun a => E (.inl a)) (leftPoly G h ((Fintype.equivFin _).symm i)))
    (fun i => let p := (Fintype.equivFin (B × Bool)).symm i
              side (E (.inr p.1)) (R p.1) p.2)

private theorem tests_iff (E : (Fin e ⊕ B) ≃ Fin d)
    (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ) (x : Fin d → ℝ) :
    x ∈ Set.range (coord (G := G) (h := h) (R := R) E) ↔
      ∀ i, eval x (tests E G h R i) ≤ 0 := by
  constructor
  · rintro ⟨p, rfl⟩ (i | i)
    · rw [tests, Sum.elim_inl, eval_rename, coord_left]
      rcases (Fintype.equivFin (I ⊕ Fin e × Bool)).symm i with j | ⟨a, u⟩
      · exact p.property.1 j
      · exact (side_iff p.val.1 a h).mpr (p.property.2.1 a) u
    · simp only [tests, Sum.elim_inr]
      apply (side_iff _ _ _).mpr
      rw [coord_right]
      exact p.property.2.2 _
  · intro hx
    let θ := x ∘ (fun a => E (.inl a))
    let y := fun j => x (E (.inr j))
    have hl (i : I ⊕ Fin e × Bool) : eval θ (leftPoly G h i) ≤ 0 := by
      simpa only [tests, Sum.elim_inl, eval_rename, Equiv.symm_apply_apply]
        using hx (.inl (Fintype.equivFin _ i))
    have hr (j : B) : |y j| ≤ R j := by
      apply (side_iff x (E (.inr j)) (R j)).mp
      intro u
      simpa only [tests, Sum.elim_inr, Equiv.symm_apply_apply]
        using hx (.inr (Fintype.equivFin _ (j, u)))
    refine ⟨⟨(θ, y), fun i => hl (.inl i),
      fun a => (side_iff θ a h).mp (fun u => hl (.inr (a, u))), hr⟩, ?_⟩
    funext i
    obtain ⟨j, rfl⟩ := E.surjective i
    cases j <;> simp [coord, θ, y]

omit [Fintype I] [Fintype B] in
private theorem compact [Finite I] [Finite B] (E : (Fin e ⊕ B) ≃ Fin d)
    (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ) :
    IsCompact (Set.range (coord (G := G) (h := h) (R := R) E)) := by
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite B
  let r : Fin d → ℝ := Sum.elim (fun _ => h) R ∘ E.symm
  refine (isCompact_Icc (a := -r) (b := r)).of_isClosed_subset ?_ ?_
  · rw [show Set.range (coord (G := G) (h := h) (R := R) E) =
        {x | ∀ i, eval x (tests E G h R i) ≤ 0} from Set.ext (tests_iff E G h R),
      Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (continuous_eval _) continuous_const
  · rintro _ ⟨p, rfl⟩
    have hp (i : Fin d) : |coord E p i| ≤ r i := by
      obtain ⟨j, rfl⟩ := E.surjective i
      cases j with
      | inl a => simpa only [r, coord, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
          using p.property.2.1 a
      | inr j => simpa only [r, coord, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
          using p.property.2.2 j
    exact ⟨fun i => (abs_le.mp (hp i)).1, fun i => (abs_le.mp (hp i)).2⟩

private def domain (E : (Fin e ⊕ B) ≃ Fin d) (G : I → MvPolynomial (Fin e) ℝ)
    (h : ℝ) (R : B → ℝ) (hb : 1 ≤ b) (hD : ∀ _ : Fin e, 1 ≤ D)
    (hg : ∀ i, (G i).totalDegree ≤ D) :
    Domain (BoxParam G h R) d (leftCount I e) (rightCount B) e D b where
  S := block E
  size := card_image_le.trans (by simp)
  g := tests E G h R
  degree := by
    rintro (i | i)
    · exact (degree_left E (left_degree G h hD hg ((Fintype.equivFin _).symm i))).mono
        le_rfl (Nat.zero_le _)
    · simp only [tests, Sum.elim_inr]
      let p := (Fintype.equivFin (B × Bool)).symm i
      have hx := (degree_right E p.1).mono (Nat.zero_le D) hb
      unfold side
      split
      · exact hx.sub (degreeBound.const _)
      · exact (degreeBound.const _).sub hx
  depends := by
    intro i x y hxy
    have he : x ∘ (fun a => E (.inl a)) = y ∘ (fun a => E (.inl a)) :=
      funext fun a => hxy _ (block_mem E a)
    simp only [tests, Sum.elim_inl, eval_rename, he]
  coord := coord E
  inj := coord_inj E G h R
  exactDomain := tests_iff E G h R
  compact := compact E G h R

end BoxDescription

open BoxDescription

/-- A rational test linear in the ordinary variables has a description
with at most e distinguished variables and two linear bounds per ordinary
coordinate. The denominator only needs to be nonzero on the parameter set. -/
theorem box_description [Fintype B] [Fintype I]
    (w : Fin J → Ω → ℝ) (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ)
    (F : BoxParam G h R → Fin J → Ω → ℝ) (den : MvPolynomial (Fin e) ℝ)
    (num : Fin J → Ω → B → MvPolynomial (Fin e) ℝ)
    (hd : e + Fintype.card B = d) (hdJ : d < J) (hL : 1 ≤ L) (hb : 3 ≤ b)
    (hI : Fintype.card I + 2 * e ≤ n ^ b) (hg : ∀ i, (G i).totalDegree ≤ n ^ b)
    (hden : den.totalDegree ≤ n ^ b) (hnum : ∀ a z j, (num a z j).totalDegree ≤ n ^ b)
    (h₀ : ∀ p : BoxParam G h R, eval p.val.1 den ≠ 0)
    (heq : ∀ p a z, F p a z = (∑ j, eval p.val.1 (num a z j) * p.val.2 j) / eval p.val.1 den) :
    Multi.Description w F d n L b e := by
  classical
  let E : (Fin e ⊕ B) ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hd)
  have hD : ∀ _ : Fin e, 1 ≤ n ^ b := by
    intro i
    have hi := i.isLt
    omega
  have hb' : 1 ≤ b := by omega
  let A := domain E G h R hb' hD hg
  let f := fun a z => ∑ j, rename (fun i => E (.inl i)) (num a z j) * X (E (.inr j))
  let g := rename (fun i => E (.inl i)) den
  refine ⟨leftCount I e, rightCount B, ?_, ?_, A, f, fun _ _ => g, ?_⟩
  · simpa only [leftCount, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, Nat.mul_comm e] using hI
  · have h2 : 2 ≤ (1 + L) ^ b :=
      (show 2 ≤ 1 + L by omega).trans (Nat.le_self_pow (by omega) _)
    simp only [rightCount, Fintype.card_prod, Fintype.card_bool]
    exact le_trans (by omega) (Nat.mul_le_mul_left J h2)
  · intro a z _
    refine ⟨?_, (degree_left E hden).mono le_rfl (Nat.zero_le b), ?_⟩
    · apply degreeBound.sum
      intro j _
      exact ((degree_left E (hnum a z j)).mul (degree_right E j)).mono le_rfl hb'
    · intro p
      change eval (coord E p) g ≠ 0 ∧ F p a z = eval (coord E p) (f a z) / eval (coord E p) g
      simp only [g, f, map_sum, map_mul, eval_rename, eval_X, coord_left, coord_right]
      exact ⟨h₀ p, heq p a z⟩

/-- Entries outside the current triangular factor are zero. -/
def boxEntry (y : B → ℝ) : Option B → ℝ
  | none => 0
  | some l => y l

/-- Rational offset minus a Gram entry in the ordinary coordinates. -/
theorem box_quadratic [Fintype B] [Fintype I]
    (w : Fin J → Ω → ℝ) (G : I → MvPolynomial (Fin e) ℝ) (h : ℝ) (R : B → ℝ)
    (F : BoxParam G h R → Fin J → Ω → ℝ) (den : MvPolynomial (Fin e) ℝ)
    (num : Fin J → Ω → MvPolynomial (Fin e) ℝ)
    (d1 d2 : Fin J → Fin n → Option B)
    (hd : e + Fintype.card B = d) (hdJ : d < J) (hL : 1 ≤ L) (hb : 3 ≤ b)
    (hI : Fintype.card I + 2 * e ≤ n ^ b) (hg : ∀ i, (G i).totalDegree ≤ n ^ b)
    (hden : den.totalDegree ≤ n ^ b) (hnum : ∀ a z, (num a z).totalDegree ≤ n ^ b)
    (h₀ : ∀ p : BoxParam G h R, eval p.val.1 den ≠ 0)
    (heq : ∀ p a z, F p a z = eval p.val.1 (num a z) / eval p.val.1 den -
      ∑ i, boxEntry p.val.2 (d1 a i) * boxEntry p.val.2 (d2 a i)) :
    Multi.Description w F d n L b e := by
  classical
  let E : (Fin e ⊕ B) ≃ Fin d := Fintype.equivFinOfCardEq (by simpa using hd)
  have hD : ∀ _ : Fin e, 1 ≤ n ^ b := by
    intro i
    have hi := i.isLt
    omega
  have hb' : 1 ≤ b := by omega
  let A := domain E G h R hb' hD hg
  let x : Option B → MvPolynomial (Fin d) ℝ :=
    fun j => match j with | none => C 0 | some l => X (E (.inr l))
  have hx (j) : degreeBound (block E) 0 1 (x j) := by
    cases j with
    | none => exact degreeBound.const _
    | some l => exact degree_right E l
  have hev (p : BoxParam G h R) (j) : eval (coord E p) (x j) = boxEntry p.val.2 j := by
    cases j <;> simp [x, boxEntry, coord_right]
  let g := rename (fun i => E (.inl i)) den
  let f := fun a z => rename (fun i => E (.inl i)) (num a z) -
    g * ∑ i, x (d1 a i) * x (d2 a i)
  refine ⟨leftCount I e, rightCount B, ?_, ?_, A, f, fun _ _ => g, ?_⟩
  · simpa only [leftCount, Fintype.card_sum, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, Nat.mul_comm e] using hI
  · have h2 : 2 ≤ (1 + L) ^ b :=
      (show 2 ≤ 1 + L by omega).trans (Nat.le_self_pow (by omega) _)
    simp only [rightCount, Fintype.card_prod, Fintype.card_bool]
    exact le_trans (by omega) (Nat.mul_le_mul_left J h2)
  · intro a z _
    refine ⟨?_, (degree_left E hden).mono le_rfl (Nat.zero_le b), ?_⟩
    · apply degreeBound.sub ((degree_left E (hnum a z)).mono le_rfl (Nat.zero_le b))
      have hd' : degreeBound (block E) 0 2 (∑ i, x (d1 a i) * x (d2 a i)) := by
        apply degreeBound.sum
        intro j _
        exact (hx _).mul (hx _)
      exact ((degree_left E hden).mul hd').mono le_rfl (by omega)
    · intro p
      change eval (coord E p) g ≠ 0 ∧ F p a z = eval (coord E p) (f a z) / eval (coord E p) g
      simp only [g, f, map_sub, map_sum, map_mul, eval_rename, coord_left, hev]
      refine ⟨h₀ p, ?_⟩
      rw [heq, sub_div, mul_div_cancel_left₀ _ (h₀ p)]

end SmoothedSDP.Lattice
