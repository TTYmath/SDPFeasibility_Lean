import SmoothedSDP.RationalSpace
import SmoothedSDP.Residues

/-!
# Counting integral labels in a linear image of a box

If the coordinates relative to an integral matrix K lie in the closed
unit box, two labels in the same residue class modulo 3K must agree.
A matrix of maximal absolute determinant with columns among the labels
automatically has the required coordinate bound. We also treat labels
in the rational row space of a surjective integral matrix.
-/

namespace SmoothedSDP.Lattice

open Matrix Finset Submodule

variable {h e : ℕ}

private theorem cramer_of_mulVec {R : Type} [CommRing R]
    (K : Matrix (Fin h) (Fin h) R) (u : Fin h → R) :
    K.cramer (K.mulVec u) = K.det • u := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]

/-- A bound on each replacement determinant gives an injection into the
residue classes modulo 3K. This works even for lower-dimensional sets. -/
theorem label_count_cramer (K : Matrix (Fin h) (Fin h) ℤ) (hK : K.det ≠ 0)
    (S : Finset (Fin h → ℤ))
    (hdet : ∀ z ∈ S, ∀ i, |(K.updateCol i z).det| ≤ |K.det|) :
    (S.card : ℝ) ≤ 3 ^ h * |(K.det : ℝ)| := by
  let M := (3 : ℤ) • K
  have hM : M.det ≠ 0 := by
    rw [show M = (3 : ℤ) • K from rfl, det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hK
  let U := M.toLin'.range
  let f : S → ((Fin h → ℤ) ⧸ U) := fun z => U.mkQ z.val
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨u, hu⟩ := (Submodule.Quotient.eq U).mp
      (show Submodule.Quotient.mk x.val = Submodule.Quotient.mk y.val from hxy)
    change ((3 : ℤ) • K).mulVec u = x.val - y.val at hu
    have hdiff : K.cramer x.val - K.cramer y.val = (3 : ℤ) • K.det • u := by
      rw [← map_sub, ← hu, smul_mulVec, map_smul, cramer_of_mulVec]
    have hu0 : u = 0 := by
      ext i
      change u i = 0
      by_contra hi
      have hle := (abs_sub (K.cramer x.val i) (K.cramer y.val i)).trans
        (add_le_add (hdet x.val x.property i) (hdet y.val y.property i))
      have he := congrFun hdiff i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at he
      rw [he, abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 3)] at hle
      have hlow := le_mul_of_one_le_right (abs_nonneg K.det) (Int.one_le_abs hi)
      linarith only [hle, hlow, abs_pos.mpr hK]
    apply Subtype.ext
    rw [hu0, Matrix.mulVec_zero] at hu
    exact sub_eq_zero.mp hu.symm
  have hcard := quotient_card M hM
  letI := Nat.finite_of_card_ne_zero (hcard.trans_ne (Int.natAbs_ne_zero.mpr hM))
  have hle := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hcard] at hle
  have hz : (S.card : ℤ) ≤ |M.det| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  unfold M at hz
  rw [det_smul, Fintype.card_fin, abs_mul, abs_pow,
    abs_of_pos (by decide : (0 : ℤ) < 3)] at hz
  exact_mod_cast hz

/-- Integral points in the image of the closed coordinate unit box
under an integral, nonsingular linear map. -/
theorem label_count_box (K : Matrix (Fin h) (Fin h) ℤ) (hK : K.det ≠ 0)
    (S : Finset (Fin h → ℤ))
    (hbox : ∀ z ∈ S, ∃ x : Fin h → ℝ, (toReal K).mulVec x = realVec z ∧ ∀ i, |x i| ≤ 1) :
    (S.card : ℝ) ≤ 3 ^ h * |(K.det : ℝ)| := by
  apply label_count_cramer K hK S
  intro z hz i
  obtain ⟨x, hx, hb⟩ := hbox z hz
  have hmap : toReal (K.updateCol i z) = (toReal K).updateCol i (realVec z) := by
    ext k l
    by_cases he : l = i
    · subst l
      simp only [toReal, Matrix.map_apply, updateCol_self, realVec]
    · simp only [toReal, Matrix.map_apply, updateCol_ne he]
  have hle : |(toReal (K.updateCol i z)).det| ≤ |(toReal K).det| := by
    rw [hmap, ← cramer_apply, ← hx, cramer_of_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb i)
  rw [toReal, toReal, ← Int.cast_det, ← Int.cast_det] at hle
  exact_mod_cast hle

/-- A spanning family gives a nonsingular choice of columns, by expanding
the determinant of the product with a right inverse. -/
private theorem nonsingular_columns (S : Finset (Fin h → ℤ))
    (hspan : span ℝ (realVec '' (↑S : Set (Fin h → ℤ))) = ⊤) :
    ∃ K : Matrix (Fin h) (Fin h) ℤ, (∀ i, K.col i ∈ S) ∧ K.det ≠ 0 := by
  let Q : Matrix (Fin h) S ℝ := Matrix.of fun i z => realVec z.val i
  have hQ : Function.Surjective Q.mulVec := by
    change Function.Surjective Q.toLin'
    rw [← LinearMap.range_eq_top, range_toLin']
    rw [Set.image_eq_range] at hspan
    exact hspan
  obtain ⟨T, hT⟩ := mulVec_surjective_iff_exists_right_inverse.mp hQ
  have hnz : (Q * T).det ≠ 0 := by rw [hT, det_one]; exact one_ne_zero
  rw [det_column_expansion] at hnz
  obtain ⟨f, _, hf⟩ := exists_ne_zero_of_sum_ne_zero hnz
  let K : Matrix (Fin h) (Fin h) ℤ := Matrix.of fun i j => (f j).val i
  refine ⟨K, fun i => (f i).property, ?_⟩
  have he : (K.det : ℝ) = (Q.submatrix id f).det := Int.cast_det K
  exact Int.cast_ne_zero.mp (he.trans_ne (left_ne_zero_of_mul hf))

/-- Select integral columns of maximal absolute determinant and count
the entire family in the corresponding box. -/
theorem label_count (S : Finset (Fin h → ℤ)) (hS : S.Nonempty)
    (hspan : span ℝ (realVec '' (↑S : Set (Fin h → ℤ))) = ⊤) :
    ∃ Z : Matrix (Fin h) (Fin h) ℤ, (∀ i, Z.col i ∈ S) ∧ Z.det ≠ 0 ∧
      (S.card : ℝ) ≤ 3 ^ h * |(Z.det : ℝ)| ∧
      ∀ B : Matrix (Fin h) (Fin h) ℤ, (∀ i, B.col i ∈ S) → |B.det| ≤ |Z.det| := by
  obtain ⟨z, hz⟩ := hS
  letI : Nonempty S := ⟨⟨z, hz⟩⟩
  let M (f : Fin h → S) := Matrix.of fun i j => (f j).val i
  obtain ⟨f, hf⟩ := Finite.exists_max fun f => |(M f).det|
  let Z := M f
  have hZ (i) : Z.col i ∈ S := (f i).property
  have hmax (B : Matrix (Fin h) (Fin h) ℤ) (hB : ∀ i, B.col i ∈ S) :
      |B.det| ≤ |Z.det| := hf (fun i => ⟨B.col i, hB i⟩)
  obtain ⟨K, hK, hk⟩ := nonsingular_columns S hspan
  have hne : Z.det ≠ 0 := abs_pos.mp ((abs_pos.mpr hk).trans_le (hmax K hK))
  refine ⟨Z, hZ, hne, label_count_cramer Z hne S ?_, hmax⟩
  intro x hx i
  apply hmax
  intro j
  by_cases hj : j = i
  · subst j
    rw [show (Z.updateCol i x).col i = x by ext; exact updateCol_self]
    exact hx
  · rw [show (Z.updateCol i x).col j = Z.col j by ext; exact updateCol_ne hj]
    exact hZ j

/-- The integral section of C gives coordinates on the labels in its
row space. Their span fills the entire coordinate space. -/
private theorem lifted_labels (C : Matrix (Fin h) (Fin e) ℤ)
    (hC : Function.Surjective C.mulVec) (S : Finset (Fin e → ℤ))
    (hspan : span ℝ (realVec '' (↑S : Set (Fin e → ℤ))) = realRowSpace C) :
    ∃ T : Finset (Fin h → ℤ), T.card = S.card ∧
      (∀ z, z ∈ T ↔ C.transpose.mulVec z ∈ S) ∧ span ℝ (realVec '' (↑T : Set (Fin h → ℤ))) = ⊤ := by
  obtain ⟨R, hR⟩ := integer_right_inverse C hC
  have hleft (z : Fin h → ℤ) : Rᵀ.mulVec (Cᵀ.mulVec z) = z := by
    rw [mulVec_mulVec, ← transpose_mul, hR, transpose_one, one_mulVec]
  have hright (q : Fin e → ℤ) (hq : q ∈ S) : Cᵀ.mulVec (Rᵀ.mulVec q) = q := by
    have hq' : realVec q ∈ realRowSpace C := by
      rw [← hspan]
      exact subset_span (Set.mem_image_of_mem realVec hq)
    obtain ⟨z, rfl⟩ := (integer_mem_realRowSpace hC q).mp hq'
    rw [hleft]
  let T := S.image Rᵀ.mulVec
  have hm (z) : z ∈ T ↔ Cᵀ.mulVec z ∈ S := by
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hz
      rwa [hright q hq]
    · intro hz
      exact mem_image.mpr ⟨_, hz, hleft z⟩
  have hcard : T.card = S.card := by
    apply Finset.card_image_of_injOn
    intro q hq w hw he
    exact (hright q hq).symm.trans ((congrArg Cᵀ.mulVec he).trans (hright w hw))
  refine ⟨T, hcard, hm, ?_⟩
  let F := (toReal R)ᵀ.toLin'
  have hsub : (realRowSpace C).map F ≤ span ℝ (realVec '' (↑T : Set (Fin h → ℤ))) := by
    rw [← hspan, map_span, span_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact subset_span ⟨Rᵀ.mulVec q, mem_image_of_mem _ hq, (realVec_mul Rᵀ q).symm⟩
  have hCR : toReal C * toReal R = 1 := by
    change C.map (Int.castRingHom ℝ) * R.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, hR, Matrix.map_one _ (map_zero _) (map_one _)]
  apply top_unique
  intro x _
  apply hsub
  refine ⟨(toReal C)ᵀ.mulVec x, (mem_realRowSpace C _).mpr ⟨x, rfl⟩, ?_⟩
  unfold F
  rw [toLin'_apply, mulVec_mulVec, ← transpose_mul, hCR, transpose_one, one_mulVec]

/-- The same count in intrinsic integer coordinates on the row space
of a surjective integer matrix. Surjectivity makes the lifts unique. -/
theorem label_count_lift (C : Matrix (Fin h) (Fin e) ℤ)
    (hC : Function.Surjective C.mulVec) (S : Finset (Fin e → ℤ)) (hS : S.Nonempty)
    (hspan : span ℝ (realVec '' (↑S : Set (Fin e → ℤ))) = realRowSpace C) :
    ∃ Z : Matrix (Fin h) (Fin h) ℤ, (∀ i, Cᵀ.mulVec (Z.col i) ∈ S) ∧ Z.det ≠ 0 ∧
      (S.card : ℝ) ≤ 3 ^ h * |(Z.det : ℝ)| ∧
      ∀ B : Matrix (Fin h) (Fin h) ℤ, (∀ i, Cᵀ.mulVec (B.col i) ∈ S) → |B.det| ≤ |Z.det| := by
  obtain ⟨T, hcard, hm, hT⟩ := lifted_labels C hC S hspan
  have ht : T.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Finset.card_pos.mpr hS)
  obtain ⟨Z, hZ, hne, hbound, hmax⟩ := label_count T ht hT
  rw [hcard] at hbound
  exact ⟨Z, fun i => (hm _).mp (hZ i), hne, hbound,
    fun B hB => hmax B (fun i => (hm _).mpr (hB i))⟩

end SmoothedSDP.Lattice
