import SmoothedSDP.HighSpaceBase

/-!
# A deterministic cheapest rational extension

At fixed rank the square of the height is a positive integer. Minimize
this integer separately at each rank and compare the finitely many costs.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix Module Real Submodule Lattice
open scoped RealInnerProductSpace

variable {p j : ℕ} {W : ℝ} {V : Submodule ℝ (Fin p → ℝ)}

private def Extends (V : Submodule ℝ (Fin p → ℝ)) (Q : Matrix (Fin j) (Fin p) ℤ) : Prop :=
  Function.Surjective Q.mulVec ∧ V ≤ realRowSpace Q

private theorem least_height (h : ∃ Q : Matrix (Fin j) (Fin p) ℤ, Extends V Q) :
    ∃ Q : Matrix (Fin j) (Fin p) ℤ, Extends V Q ∧
      ∀ B : Matrix (Fin j) (Fin p) ℤ, Extends V B → height Q ≤ height B := by
  let S := {Q : Matrix (Fin j) (Fin p) ℤ | Extends V Q}
  let φ := fun Q : Matrix (Fin j) (Fin p) ℤ => (Q * Qᵀ).det.toNat
  let wf := (measure φ).wf
  let Q := wf.min S h
  have hQ : Extends V Q := wf.min_mem S h
  refine ⟨Q, hQ, fun B hB => Real.sqrt_le_sqrt (Int.cast_le.mpr ?_)⟩
  have hle : φ Q ≤ φ B := le_of_not_gt (wf.not_lt_min S (show B ∈ S from hB))
  have hdet : (0 : ℤ) ≤ (B * Bᵀ).det := zero_le_one.trans (gram_det_ge_one B hB.1)
  have hcast := Int.toNat_le.mp hle
  rwa [Int.toNat_of_nonneg hdet] at hcast

/-- This minimum is over all rational extensions, including V itself
when V is rational. -/
theorem exists_min_extension (hW : 1 < W) (V : Submodule ℝ (Fin p → ℝ)) :
    ∃ U : Submodule ℝ (Fin p → ℝ), RationalSpan U ∧ V ≤ U ∧
      ∀ F : Submodule ℝ (Fin p → ℝ), RationalSpan F → V ≤ F → spaceCost W U ≤ spaceCost W F := by
  classical
  let I := {j : ℕ | ∃ Q : Matrix (Fin j) (Fin p) ℤ, Extends V Q}
  have hI : I.Finite := (Set.finite_Iic p).subset (by
    rintro j ⟨Q,hQ⟩
    exact rows_le_cols Q hQ.1)
  letI := hI.fintype
  let R := (1 : Matrix (Fin p) (Fin p) ℤ)
  have hs : Function.Surjective R.mulVec := fun x => ⟨x,one_mulVec x⟩
  have hh : realRowSpace R = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_realRowSpace hs,finrank_pi,Fintype.card_fin]
  letI : Nonempty I := ⟨⟨p,R,hs,by rw [hh]; exact le_top⟩⟩
  choose B hB hmin using fun i : I => least_height (j := i.val) (V := V) i.property
  obtain ⟨i,hi⟩ := Finite.exists_min fun k : I => spaceCost W (realRowSpace (B k))
  refine ⟨_,realRowSpace_rational (B i),(hB i).2,?_⟩
  intro F hf hle
  obtain ⟨e,Q,hQ,_,hF,_⟩ := rational_space F hf
  have heq : F = realRowSpace Q := Submodule.ext hF
  rw [heq] at hle ⊢
  let k : I := ⟨e,Q,hQ,hle⟩
  refine (hi k).trans ?_
  unfold spaceCost
  rw [spaceHeight_realRowSpace (hB k).1, spaceHeight_realRowSpace hQ,
    finrank_realRowSpace (hB k).1, finrank_realRowSpace hQ]
  exact add_le_add_left (logb_le_logb_of_le hW
    (zero_lt_one.trans_le (one_le_height (hB k).1)) (hmin k Q ⟨hQ,hle⟩)) _

/-- Ties are broken once as a function of W and V. -/
def minExtension (W : ℝ) (V : Submodule ℝ (Fin p → ℝ)) : Submodule ℝ (Fin p → ℝ) :=
  if hW : 1 < W then (exists_min_extension hW V).choose else ⊤

theorem minExtension_spec (hW : 1 < W) (V : Submodule ℝ (Fin p → ℝ)) :
    RationalSpan (minExtension W V) ∧ V ≤ minExtension W V ∧
      ∀ F : Submodule ℝ (Fin p → ℝ), RationalSpan F → V ≤ F →
        spaceCost W (minExtension W V) ≤ spaceCost W F := by
  rw [minExtension,dif_pos hW]
  exact (exists_min_extension hW V).choose_spec

/-- Add the normal z to the excluded space. -/
def extendBy (V : Submodule ℝ (Fin p → ℝ)) (z : Fin p → ℤ) :=
  V ⊔ ℝ ∙ realVec z

theorem extendBy_rational (hv : RationalSpan V) (z : Fin p → ℤ) :
    RationalSpan (extendBy V z) := by
  obtain ⟨S,hS⟩ := hv
  exact ⟨S ∪ {z},by rw [Set.image_union,Set.image_singleton,span_union,extendBy,hS]⟩

/-- The next available space depends only on the current one, the
integer normal and the base W, and is independent of the input. -/
def nextSpace (W : ℝ) (L : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (z : Fin p → ℤ) :=
  let V := Lᗮ.map (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).toLinearMap
  freeSpace (minExtension W (extendBy V z))

theorem nextSpace_free (W : ℝ) (V : Submodule ℝ (Fin p → ℝ)) (z : Fin p → ℤ) :
    nextSpace W (freeSpace V) z = freeSpace (minExtension W (extendBy V z)) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin p → ℝ)
  have h : (freeSpace V)ᗮ.map e.toLinearMap = V := by
    unfold freeSpace
    rw [orthogonal_orthogonal]
    apply Submodule.ext
    intro x
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      exact hw
    · exact fun hx => ⟨_,⟨x,hx,rfl⟩,rfl⟩
  unfold nextSpace
  dsimp only
  rw [h]

end SmoothedSDP.Translation
