import SmoothedSDP.XShape

/-!
# Width of the trailing principal block

Choose the shortest suffix with at least m independent matrix positions.
Deleting one more column would leave fewer than m positions.
-/

noncomputable section
namespace SmoothedSDP.Lattice

variable {n m r : ℕ}

private def trailCore (n r : ℕ) : Trail n r ≃ Core (n - r) (n - r) where
  toFun p := by
    have h₁ := p.property.1
    have h₂ := p.property.2
    exact ⟨(⟨p.val.2.val - r, by omega⟩, ⟨p.val.1.val - r, by omega⟩), by
      simp only [Fin.le_def]
      omega⟩
  invFun p := by
    have h₂ := p.property.2
    exact ⟨(⟨r + p.val.2.val, by omega⟩, ⟨r + p.val.1.val, by omega⟩), by
      simp only [Fin.le_def]
      omega⟩
  left_inv p := Subtype.ext (Prod.ext (Fin.ext (Nat.add_sub_of_le p.property.1))
      (Fin.ext (Nat.add_sub_of_le (p.property.1.trans p.property.2))))
  right_inv p := Subtype.ext (Prod.ext (Fin.ext (Nat.add_sub_cancel_left r p.val.1.val))
      (Fin.ext (Nat.add_sub_cancel_left r p.val.2.val)))

theorem card_Trail (hr : r ≤ n) : Fintype.card (Trail n r) = triangleDim (n - r) := by
  rw [Fintype.card_congr (trailCore n r), card_Core le_rfl]
  have h := coreSize_add_tail (le_refl (n - r))
  simpa only [show n - r - (n - r) = 0 by omega, show triangleDim 0 = 0 by simp [triangleDim],
    add_zero] using h

private theorem triangle_succ (r : ℕ) :
    triangleDim (r + 1) = triangleDim r + (r + 1) := by
  simp only [triangleDim, Sym2.card, Fintype.card_fin]
  rw [Nat.choose_succ_succ' (r + 1) 1, Nat.choose_one_right, add_comm]

/-- The last n−r columns carry between m and 3m independent entries.
The width n−r is at most m. -/
theorem exists_tail_width (hm : 1 ≤ m) (hmn : m ≤ triangleDim n) :
    ∃ r : ℕ, r ≤ n ∧ n - r ≤ m ∧ m ≤ Fintype.card (Trail n r) ∧
      Fintype.card (Trail n r) ≤ 3 * m := by
  classical
  have hex : ∃ i, m ≤ triangleDim i := ⟨n, hmn⟩
  let k := Nat.find hex
  have hk : k ≤ n := Nat.find_min' hex hmn
  have hlo : m ≤ triangleDim k := Nat.find_spec hex
  have hle : m ≤ triangleDim m := by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      rw [triangle_succ]
      omega
  have hkm : k ≤ m := Nat.find_min' hex hle
  refine ⟨n - k, Nat.sub_le _ _, by omega, ?_⟩
  rw [card_Trail (Nat.sub_le _ _), Nat.sub_sub_self hk]
  refine ⟨hlo, ?_⟩
  have h0 : triangleDim 0 = 0 := by simp [triangleDim]
  have hk₀ : 0 < k := by
    by_contra! h
    rw [show k = 0 by omega, h0] at hlo
    omega
  have he : triangleDim (k - 1) < m := lt_of_not_ge
    (Nat.find_min hex (show k - 1 < k by omega))
  have ht := triangle_succ (k - 1)
  rw [Nat.sub_add_cancel hk₀] at ht
  omega

end SmoothedSDP.Lattice
