import SmoothedSDP.XShape
import SmoothedSDP.XPivotSchur
import SmoothedSDP.PivotPatterns

/-!
# Common denominator for harmonic columns

Each recorded column extends a coordinate vector on a suffix of the
permutation. A row of the identity selects one component of the extension
on the preceding principal block. Clearing that block's determinant thus
uses the same polynomial formula as the Schur complement.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset MvPolynomial

variable {n m E : ℕ}

private theorem harmonic_entry (σ : Equiv.Perm (Fin n))
    (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin E) ℝ))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) (j : Fin n) :
    ∃ (d : MvPolynomial (Fin E) ℝ) (v : Fin n → MvPolynomial (Fin E) ℝ),
      d.totalDegree ≤ n ∧ (∀ i, (v i).totalDegree ≤ n) ∧
      ∀ (θ : Fin E → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
        G.map (eval θ) = H → H.PosDef →
        eval θ d ≠ 0 ∧ ∀ i, eval θ (v i) = eval θ d *
          harmonicColumn H (orderedPrefix σ j.val j.isLt.le) (σ j) i := by
  let u := orderedPrefix σ j.val j.isLt.le
  let D := G.submatrix u u
  let a (i : Fin n) (l : Fin j.val) : MvPolynomial (Fin E) ℝ :=
    C ((1 : Matrix (Fin n) (Fin n) ℝ) i (u l))
  let b (l : Fin j.val) := G (u l) (σ j)
  let g (i : Fin n) : MvPolynomial (Fin E) ℝ := C ((Pi.single (σ j) 1 : Fin n → ℝ) i)
  have hd (l k) : (D l k).totalDegree ≤ 1 := hG _ _
  refine ⟨D.det, fun i => Multi.pivotNumerator D (a i) b (g i) 1,
    (Multi.det_affine_degree _ hd).trans j.isLt.le, ?_, ?_⟩
  · intro i
    refine le_trans (Multi.pivotNumerator_degree _ _ _ _ _ hd ?_ (fun _ => hG _ _) ?_) j.isLt
    · intro l
      simp [a]
    · simp [g]
  intro θ H hH hp
  have hm : D.map (eval θ) = H.submatrix u u := by rw [← hH]; rfl
  have hn : (D.map (eval θ)).det ≠ 0 := by
    rw [hm]
    exact pivot_det_ne_zero hp u.injective
  have hdet : eval θ D.det ≠ 0 := ((eval θ).map_det D).trans_ne hn
  have hb : eval θ ∘ b = crossColumn H u (σ j) := by rw [← hH]; rfl
  have ha (i : Fin n) (z : Fin j.val → ℝ) : (eval θ ∘ a i) ⬝ᵥ z = scatter u z i := by
    have h := congrFun (mulVec_scatter (1 : Matrix (Fin n) (Fin n) ℝ) u z) i
    rw [one_mulVec] at h
    rw [h]
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, a, eval_C, submatrix_apply]
    rfl
  refine ⟨hdet, fun i => ?_⟩
  have h := Multi.eval_pivotNumerator D (a i) b (g i) 1 θ hn
  rw [div_eq_iff hdet, one_mul, ha, hb, hm, mul_comm] at h
  simp only [g, eval_C] at h
  exact h

/-- Only the suffix of the permutation has to agree with the greedy
order. The matrix is zero on all columns preceding the recorded suffix. -/
theorem harmonic_polynomial (k : XShape n m)
    (G : Matrix (Fin n) (Fin n) (MvPolynomial (Fin E) ℝ))
    (hG : ∀ i j, (G i j).totalDegree ≤ 1) :
    ∃ (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin E) ℝ)) (q : MvPolynomial (Fin E) ℝ),
      (∀ i j, (F i j).totalDegree ≤ n ^ 3) ∧ q.totalDegree ≤ n ^ 3 ∧
      ∀ (θ : Fin E → ℝ) (H : Matrix (Fin n) (Fin n) ℝ) (τ : Equiv.Perm (Fin n)) (P : XPivot H τ),
        G.map (eval θ) = H → (∀ j : Fin n, k.r ≤ j.val → k.σ j = τ j) →
        eval θ q ≠ 0 ∧ (∀ i j, k.r ≤ j.val → eval θ (F i j) = eval θ q * P.U i j) ∧
          ∀ i j, j.val < k.r → eval θ (F i j) = 0 := by
  choose d v hd hv he using harmonic_entry k.σ G hG
  let F := Matrix.of fun (i j : Fin n) =>
    if k.r ≤ j.val then (∏ l ∈ univ.erase j, d l) * v j i else 0
  have hle : n ^ 2 ≤ n ^ 3 := by
    cases n with
    | zero => decide
    | succ k => exact Nat.pow_le_pow_right (by omega) (by decide)
  have hprod (S : Finset (Fin n)) : (∏ l ∈ S, d l).totalDegree ≤ S.card * n := by
    apply (totalDegree_finsetProd _ _).trans
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := S) (f := fun l => (d l).totalDegree)
        (g := fun _ => n) fun l _ => hd l)
  refine ⟨F, ∏ j, d j, ?_, ?_, ?_⟩
  · intro i j
    rw [show F i j = _ from Matrix.of_apply _ _ _]
    split
    · refine le_trans ((totalDegree_mul _ _).trans
        ((Nat.add_le_add (hprod _) (hv j i)).trans_eq ?_)) hle
      rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, ← Nat.succ_mul,
        Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.zero_le j.val |>.trans_lt j.isLt), sq]
    · simp
  · refine le_trans ?_ hle
    simpa only [card_univ, Fintype.card_fin, sq] using hprod univ
  intro θ H τ P hH hτ
  have hh (j : Fin n) := he j θ H hH P.pd
  refine ⟨?_, ?_, ?_⟩
  · rw [map_prod]
    exact prod_ne_zero_iff.mpr fun j _ => (hh j).1
  · intro i j hj
    change eval θ (F i j) = eval θ (∏ l, d l) * P.U.col j i
    have hcol := P.harmonic j (isPivotPrefix_of_agree hτ hj j.isLt.le)
    rw [← hτ j hj] at hcol
    simp only [F, Matrix.of_apply, if_pos hj]
    rw [← prod_erase_mul _ _ (mem_univ j), map_mul, map_mul, (hh j).2 i, hcol, mul_assoc]
  · intro i j hj
    simp [F, not_le.mpr hj]

end SmoothedSDP.Lattice
