import SmoothedSDP.Grid

/-!
# Probability of the distinguished event in the constant-bits example

The first diagonal entry of every row except the last one is set to zero.
All other entries are unrestricted, including the last row.
-/

noncomputable section
namespace SmoothedSDP.Grid

/-- Separate the constrained entries from the rest of the grid. This exact
bijection also applies when there are no constrained entries. -/
private def split_entries {n m W : ℕ} (hW : 0 < W) (last : Fin m) (j : Fin n) :
    Sample n m W ≃
      {U : Sample n m W // ∀ i, i ≠ last → (U i s(j,j)).val = 0} ×
        ({i : Fin m // i ≠ last} → Fin W) where
  toFun U :=
    (⟨fun i k => if i ≠ last ∧ k = s(j,j) then ⟨0, hW⟩ else U i k,
      by intro i hi; simp [hi]⟩, fun i => U i.val s(j,j))
  invFun p i k :=
    if h : i ≠ last ∧ k = s(j,j) then p.2 ⟨i, h.1⟩ else p.1.val i k
  left_inv U := by
    funext i k
    by_cases h : i ≠ last ∧ k = s(j,j)
    · simp [h.1, h.2]
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i k
      by_cases h : i ≠ last ∧ k = s(j,j)
      · apply Fin.ext
        simp [h.1, h.2, p.1.property i h.1]
      · simp [h]
    · funext i
      simp [i.property]

theorem zero_event {n m W : ℕ} (hW : 0 < W) (last : Fin m) (j : Fin n) :
    prob (fun U : Sample n m W => ∀ i, i ≠ last → (U i s(j,j)).val = 0) =
      1 / (W : ℝ) ^ (m - 1) := by
  have hcard : Fintype.card {i : Fin m // i ≠ last} = m - 1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun i => i = last)
  have htotal : 0 < Fintype.card (Sample n m W) := by
    rw [sample_card]
    positivity
  have hcount := Fintype.card_congr (split_entries hW last j)
  rw [Fintype.card_prod, Fintype.card_fun (α := {i : Fin m // i ≠ last}),
    Fintype.card_fin, hcard] at hcount
  unfold prob
  rw [div_eq_div_iff (by exact_mod_cast htotal.ne') (by positivity), one_mul,
      Nat.card_eq_fintype_card]
  exact_mod_cast hcount.symm

end SmoothedSDP.Grid
