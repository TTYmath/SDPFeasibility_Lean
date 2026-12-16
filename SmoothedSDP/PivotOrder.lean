import SmoothedSDP.PivotResidual

/-!
# Largest-diagonal pivot order and nested bands

At each step exchange the next position with a remaining index of
maximal residual diagonal. For a positive threshold retain the shortest
prefix after which all residual diagonals are strictly below the threshold.
Equality at the cutoff therefore retains a pivot.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix

variable {n L r s : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}

/-- Ordered pivot indices through the first r positions. -/
def «prefix» (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ n) (l : Fin r) : Fin n :=
  σ (Fin.castLE hr l)

abbrev pivotPrefix := @«prefix»

theorem prefix_injective (σ : Equiv.Perm (Fin n)) (r : ℕ) (hr : r ≤ n) :
    Function.Injective («prefix» σ r hr) :=
  σ.injective.comp (Fin.castLE_injective hr)

/-- The pivot before eliminating the column at zero-based index i. -/
def pivotValue (H : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :=
  pivotResidual H («prefix» σ i.val i.isLt.le) (σ i) (σ i)

/-- The pivot at every step dominates all residual diagonal entries,
including the zeros at already eliminated positions. -/
def LargestPivots (H : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∀ j, pivotResidual H («prefix» σ i.val i.isLt.le) j j ≤ pivotValue H σ i

theorem pivotResidual_empty (H : Matrix (Fin n) (Fin n) ℝ) (u : Fin 0 → Fin n) :
    pivotResidual H u = H := by
  ext i j
  simp [pivotResidual_apply, pivotEntry, dotProduct]

theorem pivotResidual_full (hH : H.PosDef) (σ : Equiv.Perm (Fin n)) :
    pivotResidual H («prefix» σ n le_rfl) = 0 := by
  ext i j
  obtain ⟨k, rfl⟩ := σ.surjective i
  exact pivotResidual_zero hH (prefix_injective σ n le_rfl) k j

/-- Construct a partial pivot order, preserving the previously chosen
prefix when moving the new pivot into place. -/
private theorem largest_initial (hH : H.PosDef) (r : ℕ) (hr : r ≤ n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, i.val < r → ∀ j,
      pivotResidual H («prefix» σ i.val i.isLt.le) j j ≤ pivotValue H σ i := by
  induction r with
  | zero => exact ⟨Equiv.refl _, fun i hi => (Nat.not_lt_zero i.val hi).elim⟩
  | succ r ih =>
    obtain ⟨σ, hσ⟩ := ih (by omega)
    let a : Fin n := ⟨r, hr⟩
    let R := pivotResidual H («prefix» σ r a.isLt.le)
    let I := {i : Fin n // r ≤ i.val}
    letI : Nonempty I := ⟨⟨a, le_rfl⟩⟩
    obtain ⟨t, ht⟩ := Finite.exists_max (fun i : I => R (σ i.val) (σ i.val))
    have hmax (j : Fin n) : R j j ≤ R (σ t.val) (σ t.val) := by
      obtain ⟨k, rfl⟩ := σ.surjective j
      by_cases hk : r ≤ k.val
      · exact ht ⟨k, hk⟩
      · have hz : R (σ k) (σ k) = 0 :=
          pivotResidual_zero hH (prefix_injective σ r a.isLt.le) ⟨k.val, by omega⟩ (σ k)
        rw [hz]
        exact (pivotResidual_psd hH (prefix_injective σ r a.isLt.le)).diag_nonneg
    let τ := (Equiv.swap a t.val).trans σ
    have hsame (i : Fin n) (hi : i.val < r) : τ i = σ i := by
      have hia : i ≠ a := fun he => (Nat.ne_of_lt hi) (congrArg Fin.val he)
      have hit : i ≠ t.val := fun he =>
        (Nat.ne_of_lt (hi.trans_le t.property)) (congrArg Fin.val he)
      exact congrArg σ (Equiv.swap_apply_of_ne_of_ne hia hit)
    have hpre (k : ℕ) (hk : k ≤ r) (hkn : k ≤ n) :
        «prefix» τ k hkn = «prefix» σ k hkn :=
      funext fun i => hsame _ (i.isLt.trans_le hk)
    refine ⟨τ, fun i hi j => ?_⟩
    by_cases hir : i.val < r
    · unfold pivotValue
      rw [hpre i.val hir.le, hsame i hir]
      exact hσ i hir j
    · have hia : i = a := Fin.ext (show i.val = r by omega)
      have hτ : τ a = σ t.val := congrArg σ (Equiv.swap_apply_left _ _)
      subst i
      unfold pivotValue
      rw [hpre a.val le_rfl, hτ]
      exact hmax j

theorem exists_largest_pivots (hH : H.PosDef) :
    ∃ σ : Equiv.Perm (Fin n), LargestPivots H σ := by
  obtain ⟨σ, hσ⟩ := largest_initial hH n le_rfl
  exact ⟨σ, fun i => hσ i i.isLt⟩

/-- For a fixed largest-pivot order, retain the shortest prefix making
all remaining residual diagonals strictly smaller than the threshold. -/
theorem pivot_cutoffs (hH : H.PosDef) (hdiag : ∃ j, 1 ≤ H j j)
    {σ : Equiv.Perm (Fin n)} (hσ : LargestPivots H σ)
    (ρ : ℕ → ℝ) (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i) (hρ₁ : ρ 1 ≤ 1)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → ρ k ≤ ρ i) :
    ∃ k : ℕ → ℕ, Monotone k ∧ k 0 = 0 ∧ ∃ hk : ∀ i, k i ≤ n,
      ∀ i, 1 ≤ i → i ≤ L → 1 ≤ k i ∧
        (∀ j, pivotResidual H («prefix» σ (k i) (hk i)) j j < ρ i) ∧
        ∀ l : Fin n, l.val < k i → ρ i ≤ pivotValue H σ l := by
  classical
  let P := fun i r : ℕ => ∃ hr : r ≤ n, i = 0 ∨ r = n ∨
    (i ≤ L ∧ ∀ j, pivotResidual H («prefix» σ r hr) j j < ρ i)
  have hex (i : ℕ) : ∃ r, P i r := ⟨n, le_rfl, Or.inr (Or.inl rfl)⟩
  let k := fun i => Nat.find (hex i)
  have hk (i) : k i ≤ n := (Nat.find_spec (hex i)).choose
  have hzero : k 0 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0) ⟨Nat.zero_le _, Or.inl rfl⟩)
  have hmon : Monotone k := by
    intro i j hij
    refine Nat.find_mono (p := P i) (q := P j) ?_
    rintro r ⟨hr, hj | hfull | ⟨hj, hres⟩⟩
    · exact ⟨hr, Or.inl (by omega)⟩
    · exact ⟨hr, Or.inr (Or.inl hfull)⟩
    · by_cases hi : i = 0
      · exact ⟨hr, Or.inl hi⟩
      exact ⟨hr, Or.inr (Or.inr ⟨hij.trans hj, fun a =>
        (hres a).trans_le (hmono i j (by omega) hij hj)⟩)⟩
  refine ⟨k, hmon, hzero, hk, ?_⟩
  intro i hi hiL
  have hstop (r : ℕ) (hr : r ≤ n) (h : P i r) :
      ∀ j, pivotResidual H («prefix» σ r hr) j j < ρ i := by
    rcases h with ⟨_, hi0 | rfl | ⟨_, hres⟩⟩
    · omega
    · intro j
      rw [pivotResidual_full hH σ]
      exact hρ i hi hiL
    · exact hres
  have hres := hstop (k i) (hk i) (Nat.find_spec (hex i))
  refine ⟨?_, hres, ?_⟩
  · by_contra! h
    have hp : P i 0 := (show k i = 0 by omega) ▸ (show P i (k i) from Nat.find_spec (hex i))
    obtain ⟨j, hj⟩ := hdiag
    have hz := hstop 0 (Nat.zero_le _) hp j
    rw [pivotResidual_empty] at hz
    exact hz.not_ge ((hmono 1 i le_rfl hi hiL).trans (hρ₁.trans hj))
  · intro l hl
    by_contra! h
    exact Nat.find_min (hex i) hl ⟨l.isLt.le, Or.inr (Or.inr ⟨hiL, fun j =>
      (hσ l j).trans_lt h⟩)⟩

/-- A single largest-diagonal order and nested lists of retained columns
for all of the given levels. -/
theorem pivot_order (hH : H.PosDef) (hdiag : ∃ j, 1 ≤ H j j)
    (ρ : ℕ → ℝ) (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i) (hρ₁ : ρ 1 ≤ 1)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → ρ k ≤ ρ i) :
    ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ → ℕ), Monotone k ∧ ∃ hk : ∀ i, k i ≤ n,
      (∀ i, 1 ≤ i → i ≤ L → 1 ≤ k i ∧
        ∀ j, pivotResidual H («prefix» σ (k i) (hk i)) j j ≤ ρ i) ∧
      LargestPivots H σ ∧
      (∀ i, 1 ≤ i → i ≤ L → ∀ l : Fin n, l.val < k i → ρ i ≤ pivotValue H σ l) ∧
      k 0 = 0 := by
  obtain ⟨σ, hσ⟩ := exists_largest_pivots hH
  obtain ⟨k, hmon, hz, hk, hcut⟩ := pivot_cutoffs hH hdiag hσ ρ hρ hρ₁ hmono
  exact ⟨σ, k, hmon, hk, fun i hi hiL =>
    ⟨(hcut i hi hiL).1, fun j => ((hcut i hi hiL).2.1 j).le⟩,
    hσ, fun i hi hiL => (hcut i hi hiL).2.2, hz⟩

/-! ## Monotonicity and exact membership of the pivot bands -/

private theorem scatter_dot (e : Fin r ↪ Fin s) (z : Fin r → ℝ) (v : Fin s → ℝ) :
    scatter e z ⬝ᵥ v = z ⬝ᵥ (fun i => v (e i)) := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro k hk
    simp [scatter, Function.extend_apply' _ _ _ hk]
  · intro i
    simp only [scatter, e.injective.extend_apply]

private theorem solve_pivot {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef)
    (a : Fin r → ℝ) : P.mulVec (P⁻¹.mulVec a) = a := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP.det_pos.ne'), one_mulVec]

/-- Completing the square characterizes the optimal predictor against
an arbitrary vector of coefficients. -/
private theorem pivot_gain {P : Matrix (Fin r) (Fin r) ℝ} (hP : P.PosDef)
    (a y : Fin r → ℝ) :
    2 * (y ⬝ᵥ a) - y ⬝ᵥ P.mulVec y ≤ a ⬝ᵥ P⁻¹.mulVec a := by
  let x := P⁻¹.mulVec a
  have hxa : P.mulVec x = a := solve_pivot hP a
  have he : x ⬝ᵥ P.mulVec y = y ⬝ᵥ a := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (isHermitian_iff_isSymm.mp hP.isHermitian).eq,
      hxa, dotProduct_comm]
  have h := hP.posSemidef.dotProduct_mulVec_nonneg (y - x)
  rw [star_trivial, mulVec_sub, hxa, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    he, dotProduct_comm x a] at h
  change 2 * (y ⬝ᵥ a) - y ⬝ᵥ P.mulVec y ≤ a ⬝ᵥ x
  linarith only [h]

/-- Enlarge the pivot prefix by extending the old predictor by zeros.
Optimizing over the new coefficients can only decrease the residual. -/
theorem prefix_residual_antitone (hH : H.PosDef) (σ : Equiv.Perm (Fin n))
    (hrs : r ≤ s) (hs : s ≤ n) (j : Fin n) :
    pivotResidual H («prefix» σ s hs) j j ≤
      pivotResidual H («prefix» σ r (hrs.trans hs)) j j := by
  let u := «prefix» σ r (hrs.trans hs)
  let v := «prefix» σ s hs
  let e : Fin r ↪ Fin s := ⟨Fin.castLE hrs, Fin.castLE_injective hrs⟩
  let z := (H.submatrix u u)⁻¹.mulVec (crossColumn H u j)
  have he : scatter e z ⬝ᵥ (H.submatrix v v).mulVec (scatter e z) =
      z ⬝ᵥ crossColumn H u j := by
    rw [scatter_dot, mulVec_scatter]
    change z ⬝ᵥ (H.submatrix u u).mulVec z = _
    rw [show (H.submatrix u u).mulVec z = crossColumn H u j from
      solve_pivot (hH.submatrix (prefix_injective _ _ _)) _]
  have h := pivot_gain (hH.submatrix (prefix_injective σ s hs))
    (crossColumn H v j) (scatter e z)
  change 2 * (scatter e z ⬝ᵥ crossColumn H v j) -
    scatter e z ⬝ᵥ (H.submatrix v v).mulVec (scatter e z) ≤ pivotEntry H v j j at h
  rw [he, scatter_dot] at h
  change 2 * (z ⬝ᵥ crossColumn H u j) - z ⬝ᵥ crossColumn H u j ≤ pivotEntry H v j j at h
  rw [two_mul, add_sub_cancel_right, dotProduct_comm] at h
  exact sub_le_sub_left h (H j j)

/-- The greedy pivots are nonincreasing. -/
theorem LargestPivots.antitone {σ : Equiv.Perm (Fin n)}
    (hσ : LargestPivots H σ) (hH : H.PosDef) : Antitone (pivotValue H σ) := by
  intro i j hij
  exact (prefix_residual_antitone hH σ hij j.isLt.le (σ j)).trans (hσ i _)

/-- Exact cutoff membership, including equality at the threshold. -/
theorem pivot_order_exact (hH : H.PosDef) (hdiag : ∃ j, 1 ≤ H j j)
    (ρ : ℕ → ℝ) (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i) (hρ₁ : ρ 1 ≤ 1)
    (hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → ρ k ≤ ρ i) :
    ∃ (σ : Equiv.Perm (Fin n)) (k : ℕ → ℕ), LargestPivots H σ ∧ Monotone k ∧ k 0 = 0 ∧
      ∃ hk : ∀ i, k i ≤ n, ∀ i, 1 ≤ i → i ≤ L → 1 ≤ k i ∧
        (∀ j, pivotResidual H («prefix» σ (k i) (hk i)) j j < ρ i) ∧
        ∀ l : Fin n, l.val < k i ↔ ρ i ≤ pivotValue H σ l := by
  obtain ⟨σ, hσ⟩ := exists_largest_pivots hH
  obtain ⟨k, hmon, hz, hk, hcut⟩ := pivot_cutoffs hH hdiag hσ ρ hρ hρ₁ hmono
  refine ⟨σ, k, hσ, hmon, hz, hk, fun i hi hiL => ?_⟩
  obtain ⟨hpos, hstop, hlow⟩ := hcut i hi hiL
  refine ⟨hpos, hstop, fun l => ⟨hlow l, ?_⟩⟩
  intro hl
  by_contra! hk'
  exact (hstop (σ l)).not_ge (hl.trans (prefix_residual_antitone hH σ hk' l.isLt.le _))

end SmoothedSDP.Lattice
