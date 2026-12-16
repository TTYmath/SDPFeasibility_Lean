import SmoothedSDP.PivotLDL
import SmoothedSDP.PivotInput

/-!
# Polynomial coordinates of the pivot factor

For any unit lower triangular factor in the prescribed pivot order, its
column is the residual column divided by the pivot. Cramer's rule clears
each such ratio, and a product over the columns gives a common denominator.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset MvPolynomial

variable {n e : ℕ} {H L : Matrix (Fin n) (Fin n) ℝ} {σ : Equiv.Perm (Fin n)}

/-- The normalized residual formula holds independently of the construction
of the lower triangular factor. -/
theorem ldl_residual (hp : H.PosDef) (heq : H = L * diagonal (pivotValue H σ) * Lᵀ)
    (hd : ∀ i, L (σ i) i = 1) (hu : ∀ i j, i < j → L (σ i) j = 0) (i j : Fin n) :
    pivotResidual H («prefix» σ j.val j.isLt.le) i (σ j) = pivotValue H σ j * L i j := by
  let u : Fin j.val ↪ Fin n := ⟨«prefix» σ j.val j.isLt.le, prefix_injective _ _ _⟩
  let z := (H.submatrix u u)⁻¹ *ᵥ crossColumn H u (σ j)
  let v := Pi.single (σ j) (1 : ℝ) - scatter u z
  let w := Lᵀ *ᵥ v
  have hv (a : Fin n) : (H *ᵥ v) a = pivotResidual H u a (σ j) := by
    have hrow : (H.submatrix id u).row a = crossColumn H u a :=
      funext fun k => (isHermitian_iff_isSymm.mp hp.isHermitian).apply (u k) a
    unfold v
    rw [mulVec_sub, mulVec_single_one, mulVec_scatter, Pi.sub_apply]
    change H a (σ j) - (H.submatrix id u).row a ⬝ᵥ z = _
    rw [hrow]
    rfl
  have hsum (a : Fin n) : pivotResidual H u a (σ j) =
      ∑ k, L a k * pivotValue H σ k * w k := by
    rw [← hv]
    conv_lhs => rw [heq, ← mulVec_mulVec]
    change ((L * diagonal (pivotValue H σ)) *ᵥ w) a = _
    simp only [Matrix.mulVec, dotProduct, mul_diagonal]
  have hlow : ∀ k, k < j → w k = 0 := by
    intro k
    induction k using WellFoundedLT.induction with
    | ind k ih =>
      intro hkj
      have hz : pivotResidual H u (σ k) (σ j) = 0 :=
        pivotResidual_zero hp u.injective ⟨k.val, hkj⟩ (σ j)
      rw [hsum, sum_eq_single_of_mem k (mem_univ _) ?_, hd, one_mul] at hz
      · exact (mul_eq_zero.mp hz).resolve_left (pivotValue_pos hp σ k).ne'
      · intro l _ hl
        rcases lt_or_gt_of_ne hl with hl | hl
        · rw [ih l hl (hl.trans hkj), mul_zero]
        · rw [hu k l hl, zero_mul, zero_mul]
  have hhigh (k : Fin n) (hjk : j ≤ k) : w k = L (σ j) k := by
    have hz : ((Lᵀ.submatrix id u) *ᵥ z) k = 0 := by
      rw [Matrix.mulVec, dotProduct]
      refine sum_eq_zero fun l _ => ?_
      have hl : Fin.castLE j.isLt.le l < k :=
        (show Fin.castLE j.isLt.le l < j from l.isLt).trans_le hjk
      exact mul_eq_zero_of_left (hu _ k hl) _
    unfold w v
    rw [mulVec_sub, mulVec_single_one, mulVec_scatter, Pi.sub_apply, hz, sub_zero]
    rfl
  change pivotResidual H u i (σ j) = _
  rw [hsum, sum_eq_single_of_mem j (mem_univ _) ?_, hhigh j le_rfl, hd, mul_one, mul_comm]
  intro k _ hk
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [hlow k hk, mul_zero]
  · rw [hhigh k hk.le, hu j k hk, mul_zero]

/-- Affine matrix whose evaluation gives the shifted projected matrix. -/
def pivotAffine (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ) (r : ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ) :=
  Matrix.of fun i j =>
    let z := labelPoly (Q.col (triangleIndex n i j))
    if i = j then z + C (2 * r) else C ((2 : ℝ)⁻¹) * z

theorem pivotAffine_degree (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (r : ℝ) (i j : Fin n) : (pivotAffine Q r i j).totalDegree ≤ 1 := by
  simp only [pivotAffine, Matrix.of_apply]
  split
  · exact (totalDegree_add _ _).trans (max_le (labelPoly_degree _)
      (by rw [totalDegree_C]; exact Nat.zero_le _))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact labelPoly_degree _

theorem eval_pivotAffine (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (r : ℝ) (θ : Fin e → ℝ) :
    (pivotAffine Q r).map (eval θ) =
      fromCoords ((toReal Q)ᵀ *ᵥ θ) + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [← labelMatrix_triangle]
  ext i j
  simp only [pivotAffine, Matrix.map_apply, labelMatrix, of_apply, apply_ite (eval θ),
    map_add, map_mul, eval_labelPoly, eval_C, div_eq_inv_mul]

/-- A residual column with the determinant of its leading block cleared. -/
def pivotPolyEntry (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) : MvPolynomial (Fin e) ℝ :=
  let u := «prefix» σ j.val j.isLt.le
  Multi.pivotNumerator (G.submatrix u u) (fun l => G (u l) i) (fun l => G (u l) (σ j))
    (G i (σ j)) 1

theorem pivotPolyEntry_degree (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (pivotPolyEntry G σ i j).totalDegree ≤ n := by
  unfold pivotPolyEntry
  dsimp only
  refine le_trans (Multi.pivotNumerator_degree _ _ _ _ _ ?_ ?_ ?_ ?_) j.isLt
  · exact fun _ _ => hG _ _
  · exact fun _ => hG _ _
  · exact fun _ => hG _ _
  · exact hG _ _

theorem eval_pivotPolyEntry (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (σ : Equiv.Perm (Fin n)) (θ : Fin e → ℝ) (hG : G.map (eval θ) = H) (hp : H.PosDef)
    (i j : Fin n) :
    let u := «prefix» σ j.val j.isLt.le
    eval θ (pivotPolyEntry G σ i j) = pivotResidual H u i (σ j) * (H.submatrix u u).det := by
  let u := «prefix» σ j.val j.isLt.le
  let P := G.submatrix u u
  have hp' : P.map (eval θ) = H.submatrix u u := by rw [← hG]; rfl
  have hd : (P.map (eval θ)).det ≠ 0 := by
    rw [hp']
    exact pivot_det_ne_zero hp (prefix_injective _ _ _)
  have hdet : eval θ P.det = (P.map (eval θ)).det := (eval θ).map_det P
  have hv (a b) : eval θ (G a b) = H a b := by rw [← hG]; rfl
  have hc (a) : eval θ ∘ (fun l => G (u l) a) = crossColumn H u a :=
    funext fun l => hv (u l) a
  have h := Multi.eval_pivotNumerator P (fun l => G (u l) i) (fun l => G (u l) (σ j))
    (G i (σ j)) 1 θ hd
  rw [div_eq_iff (hdet.trans_ne hd), hdet, hp', hv, hc, hc, one_mul] at h
  exact h

/-- A single positive denominator on the positive definite locus. -/
def ldlDenominator (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (σ : Equiv.Perm (Fin n)) : MvPolynomial (Fin e) ℝ :=
  ∏ j, pivotPolyEntry G σ (σ j) j

/-- For a given column, omit its denominator from the common product. -/
def ldlNumerator (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ) :=
  Matrix.of fun i j =>
    (∏ l ∈ univ.erase j, pivotPolyEntry G σ (σ l) l) * pivotPolyEntry G σ i j

theorem ldl_degree (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) (σ : Equiv.Perm (Fin n)) :
    (∀ i j, (ldlNumerator G σ i j).totalDegree ≤ n ^ 2) ∧
    (ldlDenominator G σ).totalDegree ≤ n ^ 2 := by
  have hprod (S : Finset (Fin n)) :
      (∏ l ∈ S, pivotPolyEntry G σ (σ l) l).totalDegree ≤ S.card * n := by
    apply (totalDegree_finsetProd _ _).trans
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := S) (f := fun l => (pivotPolyEntry G σ (σ l) l).totalDegree)
        (g := fun _ => n) fun l _ => pivotPolyEntry_degree G hG σ _ _)
  constructor
  · intro i j
    rw [ldlNumerator, Matrix.of_apply]
    refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hprod _) (pivotPolyEntry_degree
      G hG σ i j)).trans_eq ?_)
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, ← Nat.succ_mul,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.zero_le j.val |>.trans_lt j.isLt), sq]
  · simpa only [card_univ, Fintype.card_fin, sq, ldlDenominator] using hprod univ

theorem eval_ldl (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ))
    (θ : Fin e → ℝ) (hG : G.map (eval θ) = H) (hp : H.PosDef)
    (heq : H = L * diagonal (pivotValue H σ) * Lᵀ)
    (hd : ∀ i, L (σ i) i = 1) (hu : ∀ i j, i < j → L (σ i) j = 0) :
    0 < eval θ (ldlDenominator G σ) ∧
      ∀ i j, eval θ (ldlNumerator G σ i j) = eval θ (ldlDenominator G σ) * L i j := by
  have hdiag (j : Fin n) : eval θ (pivotPolyEntry G σ (σ j) j) =
      pivotValue H σ j * (H.submatrix («prefix» σ j.val j.isLt.le)
        («prefix» σ j.val j.isLt.le)).det :=
    eval_pivotPolyEntry G σ θ hG hp (σ j) j
  constructor
  · rw [ldlDenominator, map_prod]
    apply prod_pos
    intro j _
    rw [hdiag]
    exact mul_pos (pivotValue_pos hp σ j) (hp.submatrix (prefix_injective σ _ _)).det_pos
  · intro i j
    have hcol : eval θ (pivotPolyEntry G σ i j) =
        eval θ (pivotPolyEntry G σ (σ j) j) * L i j := by
      rw [eval_pivotPolyEntry G σ θ hG hp, ldl_residual hp heq hd hu, hdiag, mul_right_comm]
    rw [ldlNumerator, Matrix.of_apply, ldlDenominator, ← prod_erase_mul _ _ (mem_univ j),
      map_mul, map_mul, hcol, mul_assoc]

/-- Clearing the LDL factor in e distinguished variables. The actual
degree bound n² in `ldl_degree` is stronger than the cubic budget. -/
theorem ldl_polynomial (σ : Equiv.Perm (Fin n))
    (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ) (r : ℝ) :
    ∃ (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin e) ℝ)) (q : MvPolynomial (Fin e) ℝ),
      (∀ i j, (F i j).totalDegree ≤ n ^ 3) ∧ q.totalDegree ≤ n ^ 3 ∧
      ∀ (θ : Fin e → ℝ) (L : Matrix (Fin n) (Fin n) ℝ),
        let H := fromCoords ((toReal Q)ᵀ *ᵥ θ) + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
        H.PosDef → H = L * diagonal (pivotValue H σ) * Lᵀ → (∀ i, L (σ i) i = 1) →
        (∀ i j, i < j → L (σ i) j = 0) →
        eval θ q ≠ 0 ∧ ∀ i j, eval θ (F i j) = eval θ q * L i j := by
  have hle : n ^ 2 ≤ n ^ 3 := by
    cases n with
    | zero => decide
    | succ k => exact Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨hF, hq⟩ := ldl_degree (pivotAffine Q r) (pivotAffine_degree Q r) σ
  refine ⟨ldlNumerator (pivotAffine Q r) σ, ldlDenominator (pivotAffine Q r) σ,
    fun i j => (hF i j).trans hle, hq.trans hle, ?_⟩
  intro θ L H hp heq hd hu
  obtain ⟨hpos, he⟩ := eval_ldl _ θ (eval_pivotAffine Q r θ) hp heq hd hu
  exact ⟨hpos.ne', he⟩

end SmoothedSDP.Lattice
