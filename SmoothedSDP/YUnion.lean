import SmoothedSDP.YProduct
import SmoothedSDP.FromFixed

/-!
# Summing the conditional estimates for the matrix direction

Each nonempty class fixes an optimal integer row space. The basis in
its kernel is constructed from optimality. The remaining assumptions
are estimates for the second draw and a bound on their weighted sum.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Finset
variable {n m N ℓ e : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {s u : ℕ}
variable {w : Contacts hA h₀ b dual N ℓ}

/-- The records can include pivots, bands and other discrete choices.
An empty set of records is allowed if the selected event is empty. -/
def MatrixTests (w : Contacts hA h₀ b dual N ℓ) (ξ B : ℝ) (s e u : ℕ) : Prop :=
  let W := (2 : ℝ) ^ ℓ
  let a : Label := (true,s,e,u)
  let S := badGrid hA h₀ b dual N ℓ
  ∃ (I : Finset ℕ) (f : ℕ → ↥S → Prop) (r : ℕ → ℝ),
    (∀ U, selected (directions (w U)) W ξ n N m a → ∃ i ∈ I, f i U) ∧
    (∀ i ∈ I, 0 ≤ r i ∧ (∃ U, f i U) ∧
      ∃ Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ, Function.Surjective Q.mulVec ∧
        height Q = Real.sqrt u ∧ (∀ U, f i U → yContact w Q ξ s u U) ∧
        ∀ D, KernelBasis W Q D →
          ∀ V, Grid.prob (secondDrawEvent S (f i) D V) ≤ r i) ∧
    2 * ((Real.exp (31 * (m : ℝ)) *
      (W ^ (-beta W a - 4 / 100)) ^ (m - (e + 1))) * ∑ i ∈ I, r i) ≤
        (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)

theorem MatrixTests.bound (h : MatrixTests w ξ B s e u)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hm : m ≤ n ^ 2)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) (hℓ : ℓ ≤ N)
    (hf : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N) :
    prob (part (badGrid hA h₀ b dual N ℓ) (fun U =>
      selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true,s,e,u))) ≤
        (n : ℝ) ^ (B * e * m) * ((2 : ℝ) ^ ℓ) ^ ((B * ξ - 3 / 100) * e * m) := by
  classical
  obtain ⟨I, f, r, hcover, hrec, hsum⟩ := h
  let S := badGrid hA h₀ b dual N ℓ
  let M := part S (fun U => selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true,s,e,u))
  have hc : M ⊆ ∅ ∪ I.biUnion (fun i => part S (f i)) := by
    intro x hx
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,hf⟩ := hcover U (mem_filter.mp hu).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_part U hf⟩)
  refine (prob_union_bound hc).trans (le_trans ?_ hsum)
  rw [show prob (∅ : Finset (Perturbation n m ℓ)) = 0 by simp [prob], zero_add,
      Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨hr,⟨U,hU⟩,Q,hQ,hd,hsub,hsec⟩ := hrec i hi
  obtain ⟨hU',hclose⟩ := hsub U hU
  have hr₀ := inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le s)
  have had := (admissible_iff_coefficientDist (Q := Q)
    (v := directions (w U) true) hr₀).mpr ⟨hQ,hclose⟩
  have ho : profile ((2 : ℝ) ^ ℓ) (directions (w U) true) ((precisionBase N ^ s)⁻¹) =
      Real.logb ((2 : ℝ) ^ ℓ) (height Q) + 3 / 100 * (e : ℝ) := by
    rw [hd]
    exact hU'.2.2.2.2.2.2.1
  obtain ⟨D,hD⟩ := kernel_basis_of_minimizer hn (widths_le hm true) hw had ho
  exact fixed_y_product w hQ hD hn hnN hm hw hℓ hf (f i) hsub hr (hsec D hD)

/-- Remaining probability inputs to the main reduction. -/
structure Remaining (w : Contacts hA h₀ b dual N ℓ) (ξ B : ℝ) : Prop where
  translation : prob (part (badGrid hA h₀ b dual N ℓ)
    fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 360)
  vector : ∀ s e u, (false,s,e,u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    FixedX (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u
  matrix : ∀ s e u, (true,s,e,u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ → MatrixTests w ξ B s e u

theorem Remaining.rows (h : Remaining w ξ B)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hm : m ≤ n ^ 2)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) (hℓ : ℓ ≤ N)
    (hf : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N) (hB : 0 ≤ B) :
    RowBounds (badGrid hA h₀ b dual N ℓ) (fun U => directions (w U))
      n N m ((2 : ℝ) ^ ℓ) ξ B := by
  have hw₁ : 1 < (2 : ℝ) ^ ℓ :=
    lt_of_lt_of_le (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega)) (by decide)) hw
  exact FixedBounds.rows ⟨h.translation,h.vector,
    fun s e u ha => (h.matrix s e u ha).bound hn hnN hm hw hℓ hf⟩ hn hm hw₁ hB

end SmoothedSDP.Lattice
