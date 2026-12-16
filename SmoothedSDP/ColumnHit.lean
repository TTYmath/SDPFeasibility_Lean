import SmoothedSDP.ColumnModel

/-!
# From observed parameters to a single compact family of tests

The witness may depend on every column. Choose a common bound for the
coordinates and the reciprocal denominator over the finite set of
successful observations. No union bound over that continuous choice is used.
-/
noncomputable section
namespace SmoothedSDP.Lattice.ColumnModel
open MvPolynomial Matrix Scales

variable {n m e N s ℓ K : ℕ} {k : BandShape n m}
variable (M : ColumnModel k e) (N s : ℕ) (β : ℝ) (a : Fin K → Positions k)

def FitsAt (y : Fin K → ColSample m ℓ) (θ : Fin e → ℝ) : Prop :=
  eval θ M.den ≠ 0 ∧ (∀ u j, |M.invMat θ u j| ≤ precisionBase N) ∧
    ∃ (x : Fin m → ℝ) (t : ℝ) (η : Positions k → ℝ),
      (∀ j, |x j| ≤ 1) ∧ |t| ≤ contactScale N ∧ BandErrors k N s 0 η ∧
      (∀ j, |M.value θ x t η (a j) (y j)| ≤ testRadius N s m 0) ∧
      ∀ i < levels m, ∀ j,
        Grid.prob (fun z : ColSample m ℓ =>
          |M.value θ x t η (a j) z| ≤ 4 * testRadius N s m i) ≤
          ((2 : ℝ) ^ ℓ) ^ (-psi β (depth m) (i+1))

def Hit (y : Fin K → ColSample m ℓ) : Prop := ∃ θ, M.FitsAt N s β a y θ

theorem compact_hits (ℓ : ℕ) :
    ∃ h : ℝ, ∀ y : Fin K → ColSample m ℓ, M.Hit N s β a y →
      ∃ p : M.Params N s h 0,
        (∀ j, |M.row N s h (a j) p (y j)| ≤ testRadius N s m 0) ∧
        ∀ i < levels m, ∀ j,
          Grid.prob (fun z : ColSample m ℓ =>
            |M.row N s h (a j) p z| ≤ 4 * testRadius N s m i) ≤
            ((2 : ℝ) ^ ℓ) ^ (-psi β (depth m) (i+1)) := by
  classical
  have hchoose (y : Fin K → ColSample m ℓ) :
      ∃ θ, M.Hit N s β a y → M.FitsAt N s β a y θ := by
    by_cases hx : M.Hit N s β a y
    · obtain ⟨θ,hθ⟩ := hx
      exact ⟨θ,fun _ => hθ⟩
    · exact ⟨0,fun hy => (hx hy).elim⟩
  choose θ hθ using hchoose
  obtain ⟨h,hh⟩ := (Set.finite_range
    (fun y => max ‖θ y‖ |eval (θ y) M.den|⁻¹)).bddAbove
  refine ⟨h,?_⟩
  intro y hy
  obtain ⟨hd,hb,x,t,η,hx,ht,hη,hr,hf⟩ := hθ y hy
  have hmax : max ‖θ y‖ |eval (θ y) M.den|⁻¹ ≤ h := hh ⟨y,rfl⟩
  obtain ⟨hl,hi⟩ := max_le_iff.mp hmax
  have he (j) : |θ y j| ≤ h := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hl
  let p : M.Params N s h 0 :=
    ⟨(θ y, packOrd k 0 x t η), M.guards_of N h hd hb hi, he, pack_bounds hx ht hη⟩
  have eq (j) (z : ColSample m ℓ) : M.row N s h (a j) p z = M.value (θ y) x t η (a j) z := by
    change M.value (θ y) x t (ordErr (packOrd k 0 x t η)) (a j) z = _
    rw [unpack_errors hη]
  refine ⟨p,?_,?_⟩
  · intro j
    rw [eq]
    exact hr j
  · intro i hi j
    simp only [eq]
    exact hf i hi j

variable {M N s β a}
variable {θ : Fin e → ℝ} {x : Fin m → ℝ} {t : ℝ} {η g : Positions k → ℝ}
variable {D : Matrix (Positions k) (Positions k) ℝ}

/-- A row value in the model agrees with the corresponding post-inversion
coordinate whenever the chosen original column has the prescribed value. -/
theorem value_eq {f : Positions k ↪ ColIndex n e}
    (hinv : M.invMat θ = D⁻¹) (hoff : M.offset θ x t = D⁻¹ *ᵥ g)
    (j : Fin (selectedCols f).card) (y : ColSample m ℓ)
    (v : Fin (triangleDim n - e) → ℝ)
    (hv : v ((selectedCols f).equivFin.symm j).val = ∑ l, ((y l).val : ℝ) * x l) :
    M.value θ x t η (selPos f j) y = postInv D (pickCols f v) g η (selPos f j) := by
  rw [value, hinv, hoff, postInv, mulVec_sub, Pi.add_apply, Pi.sub_apply, ← add_sub_assoc]
  simp only [pickCols, selPos_spec, Sum.elim_inl,hv]

theorem hit_of_post {f : Positions k ↪ ColIndex n e} {P : Draw m (triangleDim n - e) ℓ}
    (hd : eval θ M.den ≠ 0) (hinv : M.invMat θ = D⁻¹) (hoff : M.offset θ x t = D⁻¹ *ᵥ g)
    (hD : GoodMinor n N D) (hx : ‖x‖ = 1) (ht : 0 ≤ t ∧ t ≤ contactScale N)
    (hη : BandErrors k N s 0 η)
    (hr : ∀ a, |postInv D (pickCols f (columnValues P x)) g η a| ≤ testRadius N s m 0)
    (hf : ∀ i < levels m, ∀ a j, f a = Sum.inl j →
      Grid.prob (fun y : ColSample m ℓ =>
        |postInv D (pickCols f (fun _ => ∑ l, ((y l).val : ℝ) * x l)) g η a| ≤
          4 * testRadius N s m i) ≤ ((2 : ℝ) ^ ℓ) ^ (-psi β (depth m) (i+1))) :
    M.Hit N s β (selPos f) (fun j i => P i ((selectedCols f).equivFin.symm j).val) := by
  refine ⟨θ,hd,by rw [hinv]; exact hD.entry,x,t,η,?_,by rw [abs_of_nonneg ht.1]; exact ht.2,
    hη,?_,?_⟩
  · intro j
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans_eq hx
  · intro j
    rw [value_eq hinv hoff j _ (columnValues P x) rfl]
    exact hr _
  · intro i hi j
    have he (y : ColSample m ℓ) : M.value θ x t η (selPos f j) y =
        postInv D (pickCols f (fun _ => ∑ l, ((y l).val : ℝ) * x l)) g η (selPos f j) :=
      value_eq hinv hoff j y _ rfl
    simp only [he]
    exact hf i hi _ _ (selPos_spec f j)

end SmoothedSDP.Lattice.ColumnModel
