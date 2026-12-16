import SmoothedSDP.ProfileRows

/-!
# Linear row tests at one precision

Both the direction and the fitted offsets are linear in a common
parameter. Its squared Euclidean length is bounded by one quadratic
constraint. The probability bound is independent of the chosen bound,
so finiteness of the grid also gives the unrestricted version.
-/

noncomputable section
namespace SmoothedSDP.Multi

open Finset MvPolynomial

variable {n N p d J H s : ℕ} {W ρ P : ℝ}

/-- Coordinates for a single quadratic inequality. -/
private abbrev paramBall (d : ℕ) (D : ℝ) :=
  {θ : Fin d → ℝ // (∑ i, (θ i) ^ 2) ≤ D}

private theorem paramBall_range (d : ℕ) (D : ℝ) :
    Set.range (fun θ : paramBall d D => θ.val) = {x | (∑ i, (x i) ^ 2) ≤ D} := by
  ext x
  exact ⟨by rintro ⟨θ, rfl⟩; exact θ.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

private theorem paramBall_compact (d : ℕ) (D : ℝ) :
    IsCompact (Set.range (fun θ : paramBall d D => θ.val)) := by
  rw [paramBall_range]
  have hf : Continuous (fun x : Fin d → ℝ => ∑ i, (x i) ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).pow _
  apply (isCompact_closedBall 0 (Real.sqrt D)).of_isClosed_subset (isClosed_le hf continuous_const)
  intro x hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  have hi : x i ^ 2 ≤ D :=
    (single_le_sum (f := fun j => (x j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hx
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hi

private def ballDomain (d : ℕ) (D : ℝ) (hn : 2 ≤ n) :
    Domain (paramBall d D) d 0 1 0 (n ^ 2) 2 where
  S := ∅
  size := by simp
  g := fun _ => ballPoly (Fin d) D
  degree := fun _ => (ballPoly_degree ∅ D).mono
    (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left hn 2)) le_rfl
  depends := fun i => Fin.elim0 i
  coord := fun θ => θ.val
  inj := Subtype.val_injective
  exactDomain := by
    intro x
    rw [paramBall_range, Set.mem_setOf_eq]
    constructor
    · intro hx _
      exact (eval_ballPoly x D).trans_le (sub_nonpos.mpr hx)
    · intro h
      have h' := h (.inr 0)
      rwa [eval_ballPoly, sub_nonpos] at h'
  compact := paramBall_compact d D

private def linPoly (u : Fin d → ℝ) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (u i) * X i

private theorem eval_linPoly (u θ : Fin d → ℝ) :
    eval θ (linPoly u) = u ⬝ᵥ θ := by
  simp [linPoly, map_sum, dotProduct]

private theorem linPoly_degree (u : Fin d → ℝ) : degreeBound ∅ (n ^ 2) 2 (linPoly u) := by
  apply degreeBound.sum
  intro i _
  apply degreeBound.scale
  intro b hb
  rw [support_X, mem_singleton] at hb
  subst b
  simp [Finsupp.single_apply]

/-- The data matrix acts by a linear polynomial in the common parameter.
Only one ordinary quadratic inequality is used, with no distinguished
variables. The denominator is the constant one. -/
private theorem linear_description (B : Matrix (Fin p) (Fin d) ℝ)
    (C : Matrix (Fin J) (Fin d) ℝ) (q : Fin J → Fin p → ℝ) (D : ℝ)
    (hn : 2 ≤ n) (hJ : 1 ≤ J) :
    Description (uniformRows J (Fin p → Fin H))
      (fun (θ : paramBall d D) j z =>
        (∑ k, (q j k + (z k).val) * B.mulVec θ.val k) - C.mulVec θ.val j)
      d n 1 2 0 := by
  let R := fun (j : Fin J) (z : Fin p → Fin H) =>
    (∑ k, MvPolynomial.C (q j k + (z k).val) * linPoly (B k)) - linPoly (C j)
  refine ⟨0, 1, Nat.zero_le _, by norm_num; omega, ballDomain d D hn, R,
    fun _ _ => MvPolynomial.C 1, ?_⟩
  intro j z _
  refine ⟨?_, degreeBound.const 1, ?_⟩
  · exact (degreeBound.sum (fun k _ => (linPoly_degree (n := n) (B k)).scale _)).sub
      (linPoly_degree (C j))
  · intro θ
    simp [R, ballDomain, map_sum, eval_linPoly, Matrix.mulVec]

/-- A single stage of translated linear rows, with the approximation
and profile conditions imposed on the observed event. -/
theorem linear_profile_rows (B : Matrix (Fin p) (Fin d) ℝ) (C : Matrix (Fin J) (Fin d) ℝ)
    (q : Fin J → Fin p → ℝ) (D : ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2) (hJ : 1 ≤ J)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hfloor : (W ^ (n ^ 3))⁻¹ ≤ P) (hhalf : P ≤ 1 / 2) :
    Grid.prob (fun x : Fin J → Fin p → Fin H => ∃ θ : Fin d → ℝ,
      (∑ i, (θ i) ^ 2) ≤ D ∧
      (∀ j, |(∑ k, (q j k + (x j k).val) * B.mulVec θ k) - C.mulVec θ j| ≤ ρ) ∧
      ∃ a : Fin p → ℝ, 1 ≤ (∑ k, (a k) ^ 2) ∧
        4 * ρ + (H : ℝ) * (∑ k, |a k - B.mulVec θ k|) ≤ (Lattice.precisionBase N ^ s)⁻¹ ∧
        W ^ (-Lattice.profile W a ((Lattice.precisionBase N ^ (s - 1))⁻¹) - 6 / 100) ≤ P) ≤
      Real.exp (31 * (J : ℝ)) * P ^ (J - d) := by
  let K : ℕ → Type := fun _ => paramBall d D
  let v : ∀ i, K i → Fin p → ℝ := fun _ θ => B.mulVec θ.val
  let f : ∀ i, K i → Fin J → ℝ := fun _ θ => C.mulVec θ.val
  let rate := fun i : ℕ => if i = 0 then 1 else P
  have hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ 1 → rate k ≤ rate i := by
    intro i k hi hik hk
    rw [show k = i by omega]
  have h := approx_profile_integer_rows (K := K) (L := 1) (b := 2) (E := 0) q v f
    (fun _ => d) (fun _ => s) (fun _ => ρ) rate W hn hnN hp (by decide) hJ le_rfl
    (by omega) hW hWN hH hH' (fun _ _ _ => hρ) (by intros; omega) rfl hhalf hmono hfloor
    (fun _ _ _ => hs) (fun _ _ _ _ => linear_description B C q D hn hJ)
    (by intro i hi hi'; omega)
  have h' : (n : ℝ) ^ ((2 * 2 + 6) * 0 * 1) *
      Real.exp ((21 + 5 * ((2 : ℕ) : ℝ)) * J * ((1 : ℕ) : ℝ) ^ 2) *
      (∏ i ∈ range 1, (rate (i + 1) / rate i) ^ (J - d)) =
      Real.exp (31 * (J : ℝ)) * P ^ (J - d) := by
    rw [prod_range_one]
    norm_num [rate]
  refine (Grid.prob_mono ?_).trans (h.trans_eq h')
  rintro x ⟨θ, hθ, hx, a, ha, herr, hP⟩
  refine ⟨⟨θ, hθ⟩, hx, fun i hi hi' => ⟨a, ha, herr, ?_⟩⟩
  rw [show i = 1 by omega]
  exact hP

/-- A finite sample admits a common parameter bound for all successful
observations, even if the original search space is unbounded. -/
private theorem finite_param_bound {Ω : Type} [Finite Ω] (S : Ω → (Fin d → ℝ) → Prop) :
    ∃ D : ℝ, ∀ x, (∃ θ, S x θ) → ∃ θ, (∑ i, (θ i) ^ 2) ≤ D ∧ S x θ := by
  classical
  have hf (x) : ∃ θ, (∃ t, S x t) → S x θ := by
    by_cases hx : ∃ t, S x t
    · obtain ⟨θ, hθ⟩ := hx
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose f h using hf
  obtain ⟨D, hD⟩ := (Set.finite_range (fun x => ∑ i, (f x i) ^ 2)).bddAbove
  exact ⟨D, fun x hx => ⟨f x, hD ⟨x, rfl⟩, h x hx⟩⟩

/-- The same probability bound without a prior restriction on the
coefficient vector. -/
theorem linear_profile_rows_unbounded (B : Matrix (Fin p) (Fin d) ℝ)
    (C : Matrix (Fin J) (Fin d) ℝ) (q : Fin J → Fin p → ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hp : p ≤ n ^ 2) (hJ : 1 ≤ J)
    (hW : (n : ℝ) ^ 200 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hH : W ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hs : 2 ≤ s) (hρ : 0 < ρ) (hfloor : (W ^ (n ^ 3))⁻¹ ≤ P) (hhalf : P ≤ 1 / 2) :
    Grid.prob (fun x : Fin J → Fin p → Fin H => ∃ θ : Fin d → ℝ,
      (∀ j, |(∑ k, (q j k + (x j k).val) * B.mulVec θ k) - C.mulVec θ j| ≤ ρ) ∧
      ∃ a : Fin p → ℝ, 1 ≤ (∑ k, (a k) ^ 2) ∧
        4 * ρ + (H : ℝ) * (∑ k, |a k - B.mulVec θ k|) ≤ (Lattice.precisionBase N ^ s)⁻¹ ∧
        W ^ (-Lattice.profile W a ((Lattice.precisionBase N ^ (s - 1))⁻¹) - 6 / 100) ≤ P) ≤
      Real.exp (31 * (J : ℝ)) * P ^ (J - d) := by
  let S := fun (x : Fin J → Fin p → Fin H) (θ : Fin d → ℝ) =>
    (∀ j, |(∑ k, (q j k + (x j k).val) * B.mulVec θ k) - C.mulVec θ j| ≤ ρ) ∧
    ∃ a : Fin p → ℝ, 1 ≤ (∑ k, (a k) ^ 2) ∧
      4 * ρ + (H : ℝ) * (∑ k, |a k - B.mulVec θ k|) ≤ (Lattice.precisionBase N ^ s)⁻¹ ∧
      W ^ (-Lattice.profile W a ((Lattice.precisionBase N ^ (s - 1))⁻¹) - 6 / 100) ≤ P
  obtain ⟨D, hD⟩ := finite_param_bound S
  exact (Grid.prob_mono hD).trans
    (linear_profile_rows B C q D hn hnN hp hJ hW hWN hH hH' hs hρ hfloor hhalf)

end SmoothedSDP.Multi
