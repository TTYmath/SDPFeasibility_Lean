import SmoothedSDP.Lemma6

/-!
# Lemma 6 for pairs of a matrix and a rational subspace

The index of a pair is a band shape and a member of that shape's
catalogue. Fibres of the index function partition the pairs, even if
several primitive bases, projections or orders could describe a pair.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Real Contact
variable {n m e N A : ℕ} [NeZero n] {W ξ β D : ℝ}

/-- Matrix case of the selected profile conditions, with no choice of basis. -/
structure MatrixPair (n m e N A : ℕ) [NeZero n] (W ξ β D : ℝ) where
  Y : Matrix (Fin n) (Fin n) ℝ
  E : Submodule ℝ (Fin (triangleDim n) → ℝ)
  psd : Y.PosSemidef
  norm : maxDiag Y = 1
  rational : RationalSpan E
  rank : Module.finrank ℝ E = e
  covolume : spaceHeight E = D
  close : coefficientDist (matrixCoords Y) E ≤ labelRadius N A
  optimum : profile W (matrixCoords Y) (labelRadius N A) = β
  both : ∀ s : ℕ, 1 ≤ s → s ≤ A →
    let F := profile W (matrixCoords Y) (labelRadius N s)
    β * Scales.root8 (s / (A : ℝ)) ≤ F ∧ β - F ≤ ξ * m * logb n (A / (s : ℝ))

theorem MatrixPair.represent (x : MatrixPair n m e N A W ξ β D) :
    ∃ Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ,
      Eligible m N A W ξ β D x.Y Q ∧ realRowSpace Q = x.E := by
  obtain ⟨j,Q,hQ,hj,hm,_⟩ := rational_space x.E x.rational
  have hje : j = e := hj.trans x.rank
  clear hj
  subst j
  have hE : x.E = realRowSpace Q := Submodule.ext hm
  refine ⟨Q,⟨x.psd,x.norm,?_,?_,x.optimum,x.both⟩,hE.symm⟩
  · rw [admissible_iff_coefficientDist (labelRadius_pos N A).le, ← hE]
    exact ⟨hQ,x.close⟩
  · rw [← spaceHeight_realRowSpace hQ, ← hE]
    exact x.covolume

/-- For each band shape the class indices belong to a finite type of
bounded size. An index determines the subspace and the pivot data. -/
theorem lemma6_partition (d : LabelParameters n m (triangleDim n) e N A W ξ β D) :
    ∃ (L : BandShape n m → Finset (MatrixRecord n e))
      (pick : MatrixPair n m e N A W ξ β D → Σ b, ↥(L b)),
      (∀ b, ((L b).card : ℝ) ≤ b.classBound e W ξ β D) ∧
      (∀ x, realRowSpace (pick x).2.val.2 = x.E ∧
        PivotClass N A D x.Y (pick x).1 (pick x).2.val) ∧
      ∀ x y, pick x = pick y → x.E = y.E := by
  obtain ⟨L,hsize,hall⟩ := lemma6 d
  have place (x : MatrixPair n m e N A W ξ β D) :
      ∃ a : Σ b, ↥(L b), realRowSpace a.2.val.2 = x.E ∧
        PivotClass N A D x.Y a.1 a.2.val := by
    obtain ⟨Q,hQ,hE⟩ := x.represent
    obtain ⟨b,z,hz,he,hc⟩ := hall x.Y Q hQ
    exact ⟨⟨b,⟨z,hz⟩⟩,he.trans hE,hc⟩
  choose pick hp using place
  refine ⟨L,pick,hsize,hp,?_⟩
  intro x y h
  rw [← (hp x).1, ← (hp y).1, h]

end SmoothedSDP.Lattice
