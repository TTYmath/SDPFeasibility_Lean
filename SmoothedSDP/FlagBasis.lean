import SmoothedSDP.Sections
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# An integral basis adapted to an increasing sequence of lengths

Write the independent input rows in the coordinates of an integral
basis. Their adjugate gives integral coordinates with a common nonzero
denominator d. At step i choose a least nonzero absolute i-th coordinate
among points with vanishing higher coordinates. Division by d reduces all
earlier coordinates, and division by the pivot proves generation.
-/

namespace SmoothedSDP.Lattice

open Matrix Finset
variable {e p : ℕ}

/-- The reduced i-th row and the division property of its pivot. -/
private theorem reduced_pivot
    (R T : (Fin e → ℤ) →ₗ[ℤ] (Fin e → ℤ)) (d : ℤ) (hd : d ≠ 0)
    (hRT : ∀ y, R (T y) = d • y) (i : Fin e) :
    ∃ w : Fin e → ℤ, (∀ j, i < j → R w j = 0) ∧
      (∀ j, |R w j| ≤ |d|) ∧
      ∀ x, (∀ j, i < j → R x j = 0) → ∃ q : ℤ, R x i = q * R w i := by
  classical
  let P (m : ℕ) := ∃ x, (∀ j, i < j → R x j = 0) ∧
    R x i ≠ 0 ∧ |R x i| = (m : ℤ)
  have hd' : P d.natAbs := by
    refine ⟨T (Pi.single i 1), ?_, ?_, ?_⟩
    · intro j hj
      simp [hRT, hj.ne']
    · simpa [hRT]
    · simp [hRT]
  have hex : ∃ m, P m := ⟨_, hd'⟩
  obtain ⟨u, huz, hun, hua⟩ := Nat.find_spec hex
  have hmin (x) (hx : ∀ j, i < j → R x j = 0) (hn : R x i ≠ 0) :
      |R u i| ≤ |R x i| := by
    have h := Nat.find_min' hex (m := (R x i).natAbs)
      ⟨x, hx, hn, (Int.natCast_natAbs _).symm⟩
    rw [hua, ← Int.natCast_natAbs]
    exact_mod_cast h
  have hle : |R u i| ≤ |d| := by
    rw [hua, ← Int.natCast_natAbs]
    exact_mod_cast Nat.find_min' hex hd'
  let y := fun j => if j < i then R u j / d else 0
  let w := u - T y
  have hafter (j) (hj : i ≤ j) : R w j = R u j := by
    simp [w, hRT, y, not_lt.mpr hj]
  have hz (j) (hj : i < j) : R w j = 0 := (hafter j hj.le).trans (huz _ hj)
  refine ⟨w, hz, ?_, ?_⟩
  · intro j
    rcases lt_trichotomy j i with h | rfl | h
    · have he : R w j = R u j % d := by
        simp [w, hRT, y, h, Int.emod_def, zsmul_eq_mul]
      rw [he, abs_of_nonneg (Int.emod_nonneg _ hd)]
      exact (Int.emod_lt_abs _ hd).le
    · rw [hafter _ le_rfl]
      exact hle
    · rw [hz j h, abs_zero]
      exact abs_nonneg _
  · intro x hx
    let q := R x i / R u i
    let z := x - q • u
    have hzi : R z i = R x i % R u i := by
      simp only [z, q, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Int.emod_def, mul_comm]
    have hzj (j) (hj : i < j) : R z j = 0 := by
      simp only [z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, hx _ hj, huz _ hj,
        smul_zero, sub_zero]
    have hzero : R z i = 0 := by
      by_contra hn
      have h := hmin z hzj hn
      rw [hzi, abs_of_nonneg (Int.emod_nonneg _ hun)] at h
      exact (Int.emod_lt_abs _ hun).not_ge h
    refine ⟨q, ?_⟩
    rw [hafter i le_rfl]
    simpa only [z, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_eq_zero] using hzero

/-- Eliminate the last nonzero coordinate. Each integer vector is an
integer combination of the reduced rows. -/
private theorem pivot_surjective
    (R : (Fin e → ℤ) →ₗ[ℤ] (Fin e → ℤ)) (hR : ∀ x, R x = 0 → x = 0)
    (w : Fin e → Fin e → ℤ)
    (hz : ∀ i j, i < j → R (w i) j = 0)
    (hpiv : ∀ i x, (∀ j, i < j → R x j = 0) → ∃ q : ℤ, R x i = q * R (w i) i) :
    Function.Surjective (Matrix.of w)ᵀ.mulVec := by
  let U := (Matrix.of w)ᵀ
  let L := LinearMap.range U.mulVecLin
  have hw (i) : w i ∈ L := by
    refine ⟨Pi.single i 1, ?_⟩
    rw [mulVecLin_apply, mulVec_single_one]
    rfl
  have gen (n : ℕ) (hn : n ≤ e) (x) (hx : ∀ j : Fin e, n ≤ j.val → R x j = 0) :
      x ∈ L := by
    induction n generalizing x with
    | zero =>
      rw [hR x (funext fun j => hx j (Nat.zero_le _))]
      exact L.zero_mem
    | succ n ih =>
      let i : Fin e := ⟨n, hn⟩
      obtain ⟨q, hq⟩ := hpiv i x (fun j hj => hx j hj)
      have hm : x - q • w i ∈ L := by
        refine ih (by omega) _ ?_
        intro j hj
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rcases (show i ≤ j from hj).eq_or_lt with h | h
        · rw [← h, hq, sub_self]
        · rw [hz i j h, hx j h, mul_zero, sub_zero]
      exact sub_add_cancel x (q • w i) ▸ L.add_mem hm (L.smul_mem q (hw i))
  exact fun x => gen e le_rfl x (fun j hj => False.elim (j.isLt.not_ge hj))

/-- Unimodular rows W with triangular coefficients relative to A.
Multiplication by the determinant keeps the coordinates integral. -/
theorem saturated_coordinates (A : Matrix (Fin e) (Fin e) ℤ) (hA : A.det ≠ 0) :
    ∃ W : Matrix (Fin e) (Fin e) ℤ, IsUnit W ∧
      ∃ c : Fin e → Fin e → ℤ, (∀ i k, i < k → c i k = 0) ∧
      (∀ i k, |c i k| ≤ |A.det|) ∧ ∀ i, Aᵀ *ᵥ c i = A.det • W i := by
  let R := Aᵀ.adjugate.mulVecLin
  let T := Aᵀ.mulVecLin
  have hRT (x) : R (T x) = A.det • x := by
    simp only [R, T, mulVecLin_apply, mulVec_mulVec, adjugate_mul,
      smul_mulVec, det_transpose, one_mulVec]
  have hTR (x) : T (R x) = A.det • x := by
    simp only [R, T, mulVecLin_apply, mulVec_mulVec, mul_adjugate,
      smul_mulVec, det_transpose, one_mulVec]
  have hR (x) (hx : R x = 0) : x = 0 := by
    have h := hTR x
    rw [hx, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left hA
  choose w hz hb hpiv using reduced_pivot R T _ hA hRT
  have hs := pivot_surjective R hR w hz hpiv
  refine ⟨Matrix.of w, (isUnit_transpose _).mp (mulVec_surjective_iff_isUnit.mp hs),
    fun i => R (w i), hz, hb, fun i => hTR (w i)⟩

/-- Entrywise bound for triangular combinations with coefficients bounded
by one after division by a common integer denominator. -/
private theorem triangular_bound (v : Fin e → Fin p → ℤ) (s : Fin e → ℝ)
    (hm : Monotone s) (hp : ∀ i, 0 < s i) (hb : ∀ i j, |(v i j : ℝ)| ≤ s i)
    (d : ℤ) (hd : d ≠ 0) (i : Fin e) (c : Fin e → ℤ)
    (hz : ∀ k, i < k → c k = 0) (hc : ∀ k, |c k| ≤ |d|)
    (w : Fin p → ℤ) (hw : d • w = (Matrix.of v)ᵀ *ᵥ c) (j : Fin p) :
    |(w j : ℝ)| ≤ ((e : ℝ) + 1) * s i := by
  have hdp : 0 < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
  have heq : (d : ℝ) * w j = ∑ k, (v k j : ℝ) * c k := by
    have h : d * w j = ∑ k, v k j * c k := congrFun hw j
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ hdp
  rw [← abs_mul, heq]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin e, |(d : ℝ)| * s i := by
      refine sum_le_sum fun k _ => ?_
      rcases le_or_gt k i with h | h
      · rw [abs_mul, mul_comm]
        have hc' : |(c k : ℝ)| ≤ |(d : ℝ)| := by
          simpa only [Int.cast_abs] using (Int.cast_le (R := ℝ)).mpr (hc k)
        exact mul_le_mul hc' ((hb k j).trans (hm h)) (abs_nonneg _) (abs_nonneg _)
      · rw [hz k h, Int.cast_zero, mul_zero, abs_zero]
        exact mul_nonneg hdp.le (hp i).le
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hp i).le) hdp.le

/-- Saturate the increasing flag generated by the independent input rows.
The output rows form a basis for the full integer row lattice of Q, with
length controlled at each successive index. -/
theorem flag_basis (Q : Matrix (Fin e) (Fin p) ℤ) (hQ : Function.Surjective Q.mulVec)
    (v : Fin e → Fin p → ℤ) (hv : ∀ i, ∃ z, Qᵀ.mulVec z = v i)
    (hli : LinearIndependent ℝ (fun i => realVec (v i)))
    (s : Fin e → ℝ) (hm : Monotone s) (hp : ∀ i, 0 < s i)
    (hb : ∀ i j, |(v i j : ℝ)| ≤ s i) :
    ∃ B : Matrix (Fin e) (Fin p) ℤ, Function.Surjective B.mulVec ∧
      Set.range Bᵀ.mulVec = Set.range Qᵀ.mulVec ∧
      ∀ i j, |(B i j : ℝ)| ≤ ((e : ℝ) + 1) * s i := by
  choose z hz using hv
  let A := Matrix.of z
  have heq : A * Q = Matrix.of v := by
    ext i j
    have h := congrFun (hz i) j
    simpa only [A, mulVec, dotProduct, transpose_apply, Matrix.mul_apply,
      Matrix.of_apply, mul_comm] using h
  have hA : A.det ≠ 0 := by
    have h' : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).row := by
      apply LinearIndependent.of_comp (Qᵀ.map (Int.cast : ℤ → ℝ)).mulVecLin
      have hrow : (Qᵀ.map (Int.cast : ℤ → ℝ)).mulVecLin ∘
          (A.map (Int.cast : ℤ → ℝ)).row = fun i => realVec (v i) := by
        funext i
        exact (realVec_mul Qᵀ (z i)).trans (congrArg realVec (hz i))
      rw [hrow]
      exact hli
    have hu := (Matrix.isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp h')
    rw [← Int.cast_det] at hu
    exact fun h => hu.ne_zero (by rw [h, Int.cast_zero])
  obtain ⟨W, hW, c, hz', hc, hw⟩ := saturated_coordinates A hA
  refine ⟨W * Q, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨u, hu⟩ := mulVec_surjective_iff_isUnit.mpr hW y
    obtain ⟨x, hx⟩ := hQ u
    exact ⟨x, by rw [← mulVec_mulVec, hx, hu]⟩
  · rw [transpose_mul]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨Wᵀ *ᵥ x, mulVec_mulVec _ _ _⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := mulVec_surjective_iff_isUnit.mpr ((isUnit_transpose _).mpr hW) x
      exact ⟨u, by rw [← mulVec_mulVec, hu]⟩
  · intro i j
    apply triangular_bound v s hm hp hb A.det hA i (c i) (hz' i) (hc i) ((W * Q) i) _ j
    rw [← heq, transpose_mul, ← mulVec_mulVec, hw, mulVec_smul]
    have hr : Qᵀ *ᵥ W i = (W * Q) i := by
      funext k
      simp only [mulVec, dotProduct, transpose_apply, Matrix.mul_apply, mul_comm]
    rw [hr]

end SmoothedSDP.Lattice
