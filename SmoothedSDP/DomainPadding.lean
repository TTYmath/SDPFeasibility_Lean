import SmoothedSDP.PolynomialData

/-!
# Uniform constraint counts across stages

Pad each block of inequalities with copies of the zero polynomial. This
also works when either of the original blocks is empty.
-/

namespace SmoothedSDP.Multi
open MvPolynomial

theorem Domain.pad {K : Type} {d M N E D C M' N' : ℕ}
    (A : Domain K d M N E D C) (hM : M ≤ M') (hN : N ≤ N') :
    ∃ B : Domain K d M' N' E D C, B.coord = A.coord ∧ B.S = A.S := by
  let g : (Fin M' ⊕ Fin N') → MvPolynomial (Fin d) ℝ :=
    Sum.elim (fun i => if h : i.val < M then A.g (.inl ⟨i.val, h⟩) else 0)
      (fun i => if h : i.val < N then A.g (.inr ⟨i.val, h⟩) else 0)
  have old_or_zero (b) : (∃ a, g b = A.g a) ∨ g b = 0 := by
    rcases b with i | i <;> simp only [g, Sum.elim_inl, Sum.elim_inr] <;> split
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr rfl
  have hdeg (b) : degreeBound A.S D C (g b) := by
    rcases old_or_zero b with ⟨a, h⟩ | h
    · rw [h]
      exact A.degree a
    · simp [h, degreeBound]
  have hdep (i : Fin M') (x y : Fin d → ℝ) (h : ∀ j ∈ A.S, x j = y j) :
      eval x (g (.inl i)) = eval y (g (.inl i)) := by
    simp only [g, Sum.elim_inl]
    split
    · exact A.depends _ x y h
    · rfl
  have he (x : Fin d → ℝ) : x ∈ Set.range A.coord ↔ ∀ b, eval x (g b) ≤ 0 := by
    rw [A.exactDomain]
    constructor
    · intro hx b
      rcases old_or_zero b with ⟨a, h⟩ | h
      · rw [h]
        exact hx a
      · simp [h]
    · intro hx
      rintro (i | i)
      · simpa [g, i.isLt] using hx (.inl (i.castLE hM))
      · simpa [g, i.isLt] using hx (.inr (i.castLE hN))
  exact ⟨⟨A.S, A.size, g, hdeg, hdep, A.coord, A.inj, he, A.compact⟩, rfl, rfl⟩

end SmoothedSDP.Multi
