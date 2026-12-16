import SmoothedSDP.VectorSplit

/-!
# Conditional product bound for a fixed vector record

Expose only the entries outside the chosen block before testing the first
draw. The second test can use the full first draw. Both tests quantify over
the original samples satisfying the same record predicate.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix

variable {n m H e ℓ : ℕ} {ι : Type}

private abbrev Outside (loc : ι ↪ Fin (triangleDim n)) (m H : ℕ) :=
  {j // j ∉ Set.range loc} → Fin m → Fin (H + 2 * ⌈Real.sqrt H⌉₊)

private def outsidePad (loc : ι ↪ Fin (triangleDim n)) (hH : 0 < H)
    (q : Outside loc m H) : FirstDraw n m H := by
  classical
  exact (firstReindex n m H).symm (fun i j =>
    if hj : j ∉ Set.range loc then q ⟨j,hj⟩ i else ⟨0, by omega⟩)

private theorem outsidePad_apply (loc : ι ↪ Fin (triangleDim n)) (hH : 0 < H)
    (q : Outside loc m H) (j) (hj : j ∉ Set.range loc) (i) :
    firstReindex n m H (outsidePad loc hH q) i j = q ⟨j,hj⟩ i := by
  rw [outsidePad, Equiv.apply_symm_apply, dif_pos hj]

private def blockSplit (loc : ι ↪ Fin (triangleDim n)) (hH : 0 < H) :
    FirstDraw n m H ≃ Outside loc m H × BlockDraw ι m H where
  toFun V := (fun j i => firstReindex n m H V i j.val, fun a i => firstReindex n m H V i (loc a))
  invFun p := blockFill loc (outsidePad loc hH p.1) p.2
  left_inv V := by
    apply (firstReindex n m H).injective
    funext i j
    by_cases hj : j ∈ Set.range loc
    · obtain ⟨a, rfl⟩ := hj
      exact blockFill_loc loc _ _ a i
    · rw [blockFill_outside _ _ _ _ hj, outsidePad_apply _ _ _ _ hj]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext j i
      exact (blockFill_outside loc _ _ _ j.property i).trans
        (outsidePad_apply loc hH p.1 _ j.property i)
    · funext a i
      exact blockFill_loc loc _ _ a i

variable [Fintype ι] [DecidableEq ι]

/-- Each of the selected positions supplies a fresh independent vector of
m entries after the complementary entries have been fixed. -/
theorem condition_block (loc : ι ↪ Fin (triangleDim n)) (hH : 0 < H)
    (P : FirstDraw n m H → Prop) {r : ℝ}
    (hp : ∀ V₀, Grid.prob (fun Z => P (blockFill loc V₀ Z)) ≤ r) : Grid.prob P ≤ r := by
  classical
  letI : NeZero (H + 2 * ⌈Real.sqrt H⌉₊) := ⟨by omega⟩
  have htriv : Grid.prob (fun _ : Outside loc m H => True) = 1 := by
    rw [Grid.prob_eq_finset]
    simp only [Finset.filter_true, SmoothedSDP.prob, Finset.card_univ]
    exact div_self (by positivity)
  have hb := Grid.conditional_tests (fun _ : Outside loc m H => True)
    (fun q Z => P (blockFill loc (outsidePad loc hH q) Z)) r (fun q => hp _)
  rw [htriv, one_mul] at hb
  rw [prob_equiv (blockSplit loc hH) P]
  exact (Grid.prob_mono fun _ hv => ⟨trivial, hv⟩).trans hb

variable {Q : Matrix (Fin e) (Fin m) ℤ} {B : Matrix (Fin m) (Fin (m - e)) ℤ}

/-- Vector split and the two conditional tests at a general grid width.
No independence of the selected record from either draw is required. -/
theorem grid_product_x (hB : KernelBasis H Q B)
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hH : n ^ 17 ≤ H)
    (S : Finset (Grid.Sample n m H)) (f : ↥S → Prop) (loc : ι ↪ Fin (triangleDim n))
    {pV pP : ℝ} (hpP : 0 ≤ pP)
    (hfirst : ∀ V₀, Grid.prob (vectorFirstEvent S f B loc V₀) ≤ pV)
    (hsecond : ∀ V, Grid.prob (vectorDrawEvent S f B V) ≤ pP) :
    SmoothedSDP.prob (part S f) ≤ 2 * (pV * pP) := by
  let event (X : Fin m → Matrix (Fin n) (Fin n) ℝ) := ∃ U : ↥S, f U ∧
    ∀ j, Grid.noise (U.val j) = X j
  have htop := part_le_grid_image S f event fun U hu => ⟨U, hu, fun _ => rfl⟩
  have hgrid := htop.trans (hB.grid_x hn hm hH event)
  have hpos : 0 < H := (Nat.pow_pos (show 0 < n by omega)).trans_le hH
  letI : NeZero (H + 2 * ⌈Real.sqrt H⌉₊) := ⟨by omega⟩
  letI : NeZero (secondWidth H) := ⟨(secondWidth_pos hn hH).ne'⟩
  let G := fun V => ∃ P, vectorDrawEvent S f B V P
  have hg : Grid.prob G ≤ pV := condition_block loc hpos G hfirst
  have hc := Grid.conditional_tests G (vectorDrawEvent S f B) pP hsecond
  refine hgrid.trans (mul_le_mul_of_nonneg_left
    (le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right hg hpP))) (by norm_num))
  let E := Equiv.prodCongr (Equiv.refl (FirstDraw n m H)) (vectorReindex n (m - e) H)
  rw [← prob_equiv_of_iff E (P := fun w =>
      G w.1 ∧ vectorDrawEvent S f B w.1 (vectorReindex n (m - e) H w.2))
    (R := fun w => G w.1 ∧ vectorDrawEvent S f B w.1 w.2) (fun _ => Iff.rfl)]
  refine Grid.prob_mono fun w hw => ?_
  have hh : vectorDrawEvent S f B w.1 (vectorReindex n (m - e) H w.2) := by
    rw [vectorDrawEvent, vectorRows_reindex]
    exact hw
  exact ⟨⟨_, hh⟩, hh⟩

/-- The original bit grid and the kernel basis at the corresponding real width. -/
theorem fixed_x_product (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B)
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ)
    (S : Finset (Perturbation n m ℓ)) (f : ↥S → Prop) (loc : ι ↪ Fin (triangleDim n))
    {pV pP : ℝ} (hpP : 0 ≤ pP)
    (hfirst : ∀ V₀, Grid.prob (vectorFirstEvent S f B loc V₀) ≤ pV)
    (hsecond : ∀ V, Grid.prob (vectorDrawEvent S f B V) ≤ pP) :
    SmoothedSDP.prob (part S f) ≤ 2 * (pV * pP) := by
  have hw : n ^ 17 ≤ 2 ^ ℓ := by
    have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact_mod_cast (pow_le_pow_right₀ hn₁ (show 17 ≤ 400 by decide)).trans hW
  exact grid_product_x (by push_cast; exact hB) hn hm hw S f loc hpP hfirst hsecond

end SmoothedSDP.Lattice
