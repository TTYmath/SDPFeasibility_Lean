import SmoothedSDP.Polynomials

/-!
# Counting polynomial sign patterns, including equality

Take one representative of each realized Boolean pattern. On this finite
family, a single positive gap separates the strict negative tests from
zero. On a ball containing the representatives, polynomial compression
then gives every pattern from at most e exposed signs and a bounded list
of candidate points. This is the estimate used for list refinements in
Appendix E.
-/

noncomputable section
namespace SmoothedSDP.Multi

open Finset MvPolynomial

variable {e D N : ℕ} {I : Type}

/-- Booleans for the weak inequalities. In particular, a zero evaluates to true. -/
def nonnegPattern (f : I → MvPolynomial (Fin e) ℝ) (x : Fin e → ℝ) (i : I) : Bool :=
  decide (0 ≤ eval x (f i))

/-- Enforce a negative sign with a positive gap, leaving zero available
on the nonnegative side. -/
private def signedTest (δ : ℝ) (f : MvPolynomial (Fin e) ℝ) : Bool → MvPolynomial (Fin e) ℝ
  | false => f + C δ
  | true => -f

private theorem signedTest_degree (δ : ℝ) (f : MvPolynomial (Fin e) ℝ)
    (hf : f.totalDegree ≤ D) (b : Bool) : (signedTest δ f b).totalDegree ≤ D := by
  cases b
  · exact (totalDegree_add _ _).trans (max_le hf (by simp))
  · simpa only [signedTest, totalDegree_neg] using hf

private theorem signedTest_sign {δ : ℝ} (hδ : 0 < δ) (f : MvPolynomial (Fin e) ℝ)
    (x : Fin e → ℝ) (b : Bool) (h : eval x (signedTest δ f b) ≤ 0) :
    decide (0 ≤ eval x f) = b := by
  cases b
  · simp only [signedTest, map_add, eval_C] at h
    exact decide_eq_false (by linarith)
  · simp only [signedTest, map_neg, neg_nonpos] at h
    exact decide_eq_true h

/-- A finite family of negative numbers is bounded away from zero.
The option type also covers the empty family. -/
private theorem finite_gap {α : Type} [Finite α] (g : α → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, g a < 0 → g a + δ ≤ 0 := by
  let h : Option α → ℝ
    | none => 1
    | some a => if g a < 0 then -g a else 1
  have hpos (a) : 0 < h a := by
    cases a with
    | none => exact zero_lt_one
    | some a => simp only [h]; split <;> linarith
  obtain ⟨a, ha⟩ := Finite.exists_min h
  refine ⟨h a, hpos _, fun b hb => ?_⟩
  have hle := ha (some b)
  simp only [h, if_pos hb] at hle
  linarith

private theorem representatives [Finite I] (f : I → MvPolynomial (Fin e) ℝ) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ x : Fin e → ℝ, ∃ y : Fin e → ℝ,
      (∑ j, y j ^ 2) ≤ R ∧ ∀ i, eval y (signedTest δ (f i) (nonnegPattern f x i)) ≤ 0 := by
  let P := Set.range (nonnegPattern f)
  letI : Nonempty P := ⟨nonnegPattern f 0, Set.mem_range_self _⟩
  have hp (p : P) : ∃ y, nonnegPattern f y = p.val := p.property
  choose y hy using hp
  obtain ⟨a, ha⟩ := Finite.exists_max (fun p => ∑ j, y p j ^ 2)
  obtain ⟨δ, hδ, hg⟩ := finite_gap (fun w : P × I => eval (y w.1) (f w.2))
  refine ⟨∑ j, y a j ^ 2, δ, hδ, fun x => ?_⟩
  let p : P := ⟨nonnegPattern f x, Set.mem_range_self x⟩
  refine ⟨y p, ha p, fun i => ?_⟩
  rw [show nonnegPattern f x i = nonnegPattern f (y p) i from (congrFun (hy p) i).symm]
  by_cases hi : 0 ≤ eval (y p) (f i)
  · simp [nonnegPattern, hi, signedTest]
  · simpa [nonnegPattern, hi, signedTest] using hg (p, i) (lt_of_not_ge hi)

/-- The bidegree convention for the full distinguished set reduces to total degree. -/
theorem degreeBound.of_totalDegree {f : MvPolynomial (Fin e) ℝ}
    (hf : f.totalDegree ≤ D) : degreeBound univ D 0 f := by
  intro b hb
  have h := (le_totalDegree hb).trans hf
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact ⟨h, by simp⟩

private abbrev Params (e : ℕ) (R : ℝ) := {x : Fin e → ℝ // (∑ j, x j ^ 2) ≤ R}

private theorem compact_params (e : ℕ) (R : ℝ) :
    IsCompact {x : Fin e → ℝ | (∑ j, x j ^ 2) ≤ R} := by
  refine (isCompact_closedBall 0 (Real.sqrt R)).of_isClosed_subset ?_ ?_
  · exact isClosed_le (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2))
      continuous_const
  · intro x hx
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)]
    intro i
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)).trans hx)

private def patternDomain (e D : ℕ) (R : ℝ) : Domain (Params e R) e 1 0 e (max D 2) 0 where
  S := univ
  size := by simp
  g := fun _ => ballPoly (Fin e) R
  degree := by
    intro _
    apply degreeBound.of_totalDegree
    unfold ballPoly
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le ?_)
    intro i _
    rw [totalDegree_X_pow]
    exact le_max_right _ _
  depends := by
    intro i x y h
    rw [show x = y from funext fun j => h j (mem_univ _)]
  coord := Subtype.val
  inj := Subtype.val_injective
  exactDomain := by
    intro x
    constructor
    · rintro ⟨y, rfl⟩ _
      rw [eval_ballPoly, sub_nonpos]
      exact y.property
    · intro h
      exact ⟨⟨x, by simpa only [eval_ballPoly, sub_nonpos] using h (.inl 0)⟩, rfl⟩
  compact := by
    have h : Set.range (Subtype.val : Params e R → Fin e → ℝ) =
        {x : Fin e → ℝ | (∑ j, x j ^ 2) ≤ R} := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    rw [h]
    exact compact_params e R

private theorem patternDomain_enclosed (e D : ℕ) (R : ℝ) : (patternDomain e D R).enclosed := by
  refine ⟨_, compact_params e (R + 1), ?_⟩
  intro x hx
  have h : eval x (ballPoly (Fin e) R) ≤ 1 := hx (.inl 0)
  rw [eval_ballPoly] at h
  change (∑ j, x j ^ 2) ≤ R + 1
  linarith

/-- Enumerate all sign observations decoded by the compressed lists.
The index set of candidate lists has at most (3(N+1))^e choices, and
each exposed subset has at most 2^e assignments. -/
private theorem compressed_patterns {K : Type} {C : ℕ}
    (P : K → Fin N → Bool → Prop) (h : Compressed P (fun _ _ _ => True) e C)
    (read : K → Fin N → Bool) (hread : ∀ q i b, P q i b → read q i = b) :
    ∃ S : Finset (Fin N → Bool),
      S.card ≤ (3 * (N + 1)) ^ e * (2 ^ e * C) ∧
      ∀ x : Fin N → Bool, (∃ q, ∀ i, P q i (x i)) → x ∈ S := by
  classical
  obtain ⟨L, hcard, _, hcover⟩ := h
  let T := fun s : Finset (Fin N) => univ.biUnion (fun y : ↥s → Bool => (L s y).image read)
  have ht (s) (hs : s ∈ activeSubsets N e) : (T s).card ≤ 2 ^ e * C := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ : ↥s → Bool, C := sum_le_sum (fun y _ => card_image_le.trans (hcard s y))
      _ = 2 ^ s.card * C := by
        rw [sum_const, card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (mem_filter.mp hs).2)
  have hcount : (activeSubsets N e).card ≤ (3 * (N + 1)) ^ e := by
    apply active_subset_bound (Nat.succ_pos _)
    by_cases he : e = 0
    · exact Or.inl he
    · exact Or.inr ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero he)))
  refine ⟨(activeSubsets N e).biUnion T, ?_, ?_⟩
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ ht).trans ?_)
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ hcount
  · intro x hx
    obtain ⟨s, hs, q, hq, hpass⟩ := hcover x hx
    have hmem : s ∈ activeSubsets N e :=
      mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hs⟩
    exact mem_biUnion.mpr ⟨s, hmem, mem_biUnion.mpr ⟨fun a => x a.val, mem_univ _,
      mem_image.mpr ⟨q, hq, funext fun i => hread _ _ _ (hpass i)⟩⟩⟩

private theorem pattern_capacity (N D e : ℕ) :
    (3 * (N + 1)) ^ e * (2 ^ e * capacity 1 e e 1 (max D 2) 0) =
      (972 * (N + 1) * max D 2) ^ e := by
  unfold capacity
  rw [pow_mul]
  simp only [← mul_pow]
  congr 1
  ring

private theorem fin_sign_patterns (f : Fin N → MvPolynomial (Fin e) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    ∃ S : Finset (Fin N → Bool), S.card ≤ (972 * (N + 1) * max D 2) ^ e ∧
      ∀ x, nonnegPattern f x ∈ S := by
  obtain ⟨R, δ, hδ, hrep⟩ := representatives f
  let g := fun i b => signedTest δ (f i) b
  let P := fun (q : Params e R) i b => eval q.val (g i b) ≤ 0
  have hg (i b) : degreeBound (patternDomain e D R).S (max D 2) 0 (g i b) :=
    degreeBound.of_totalDegree ((signedTest_degree δ _ (hf i) b).trans (le_max_left _ _))
  have hc := polynomial_compression (patternDomain e D R) (patternDomain_enclosed e D R)
    (J := e) (P := 1) le_rfl le_rfl (Nat.zero_le _) (by omega)
    g hg P (fun _ _ _ => True) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ => trivial)
  obtain ⟨S, hs, hcov⟩ := compressed_patterns P hc (fun q => nonnegPattern f q.val)
    (fun q i b => signedTest_sign hδ _ _ _)
  refine ⟨S, hs.trans_eq (pattern_capacity _ _ _), fun x => hcov _ ?_⟩
  obtain ⟨y, hy, hy'⟩ := hrep x
  exact ⟨⟨y, hy⟩, hy'⟩

/-- A Warren-type bound for weak polynomial signs. The finite set
contains all patterns, including those realized only at a common zero. -/
theorem sign_patterns [Fintype I] (f : I → MvPolynomial (Fin e) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) :
    ∃ S : Finset (I → Bool),
      S.card ≤ (972 * (Fintype.card I + 1) * max D 2) ^ e ∧
      ∀ x : Fin e → ℝ, (fun i => decide (0 ≤ eval x (f i))) ∈ S := by
  classical
  let t := Fintype.equivFin I
  obtain ⟨S, hs, hcov⟩ := fin_sign_patterns (f ∘ t.symm) (fun _ => hf _)
  refine ⟨S.image (fun a => a ∘ t), card_image_le.trans hs, fun x => ?_⟩
  refine mem_image.mpr ⟨_, hcov x, ?_⟩
  funext i
  simp [nonnegPattern]

/-- Two weak inequalities per index suffice to count threshold tests
with a polynomial right hand side. -/
theorem abs_sign_patterns [Fintype I] (f g : I → MvPolynomial (Fin e) ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ S : Finset (I → Bool),
      S.card ≤ (972 * (2 * Fintype.card I + 1) * max D 2) ^ e ∧
      ∀ x : Fin e → ℝ, (fun i => decide (|eval x (f i)| ≤ eval x (g i))) ∈ S := by
  classical
  let p : Bool × I → MvPolynomial (Fin e) ℝ := fun a =>
    if a.1 then g a.2 - f a.2 else f a.2 + g a.2
  have hp (a) : (p a).totalDegree ≤ D := by
    unfold p
    split
    · exact (totalDegree_sub _ _).trans (max_le (hg _) (hf _))
    · exact (totalDegree_add _ _).trans (max_le (hf _) (hg _))
  obtain ⟨S, hs, hcov⟩ := sign_patterns p hp
  rw [Fintype.card_prod, Fintype.card_bool] at hs
  refine ⟨S.image (fun u i => u (false,i) && u (true,i)), card_image_le.trans hs, fun x => ?_⟩
  refine mem_image.mpr ⟨_, hcov x, ?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  simp [p, abs_le, sub_nonneg, neg_le_iff_add_nonneg]

/-- A weak absolute threshold for a rational expression, with either
denominator sign. A negative threshold always gives false. -/
theorem abs_rational_patterns [Fintype I] (f g : I → MvPolynomial (Fin e) ℝ) (ρ : I → ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ D) (hg : ∀ i, (g i).totalDegree ≤ D) :
    ∃ S : Finset (I → Bool),
      S.card ≤ (1944 * (Fintype.card I + 1) * max D 1) ^ e ∧
      ∀ x : Fin e → ℝ, (∀ i, eval x (g i) ≠ 0) →
        (fun i => decide (|eval x (f i) / eval x (g i)| ≤ ρ i)) ∈ S := by
  classical
  let p := fun i => -testPoly (f i) (g i) (ρ i) true
  have hp (i) : (p i).totalDegree ≤ 2 * D := by
    simp only [p, totalDegree_neg, testPoly, if_true]
    apply (totalDegree_sub _ _).trans
    refine max_le ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))) ?_
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))
  obtain ⟨S, hs, hcov⟩ := sign_patterns p hp
  have he : 972 * (Fintype.card I + 1) * max (2 * D) 2 =
      1944 * (Fintype.card I + 1) * max D 1 := by
    rw [show max (2 * D) 2 = 2 * max D 1 by omega]
    ring
  rw [he] at hs
  refine ⟨S.image (fun u i => decide (0 ≤ ρ i) && u i), card_image_le.trans hs, ?_⟩
  intro x hx
  refine mem_image.mpr ⟨_, hcov x, ?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  by_cases hi : 0 ≤ ρ i
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hi, true_and, p, map_neg, neg_nonneg]
    simpa only [if_true] using testPoly_le (f i) (g i) (ρ i) true x hi (hx i)
  · simp [hi, (lt_of_not_ge hi).trans_le (abs_nonneg (eval x (f i) / eval x (g i))) |>.not_ge]

end SmoothedSDP.Multi
