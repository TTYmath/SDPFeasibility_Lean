import SmoothedSDP.XRates

/-!
# Reverse test on the m − e independent matrix rows
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales Multi Savings

variable {n m N s e : ℕ} {β W : ℝ} {Ω : Type} [Fintype Ω] [Nonempty Ω] {Y : ℕ → Type}

theorem x_second_uniform (k : XShape n m) (R : ∀ i, Y i → Fin (m - e) → Ω → ℝ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (he : e < m)
    (hs : n ^ 100 ≤ s) (hW : (n : ℝ) ^ 1000 ≤ W) (hβ : 0 ≤ β) (hle : β ≤ m)
    (hdesc : ∀ i, 1 ≤ i → i ≤ levels m → k.dP e i < m - e →
      Description (uniformRows (m - e) Ω) (R i) (k.dP e i) n (levels m) 10 (e + 1))
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ levels m → ∀ q : Y (i + 1), ∃ q' : Y i,
      ∀ j z, |R i q' j z - R (i + 1) q j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (levels m - i)) :
    Grid.prob (finalEvent (uniformRows (m - e) Ω) R (fun i => testRadius N s m (levels m-i))
      (fun i => W ^ (-reversePsi m β (levels m - i))) (levels m)) ≤ k.rateP e W β := by
  let T : Test Ω (m - e) (levels m) n 10 (e + 1) W :=
    { K := Y, w := uniformRows (m - e) Ω, R := R, d := k.dP e
      ρ := fun i => testRadius N s m (levels m - i)
      α := fun i => reversePsi m β (levels m - i)
      rows := by omega
      levels := levels_pos m, scale := levels_le_dim hm hmn
      size := by omega
      degree := by decide
      base := reverse_base hn hW
      nonneg := uniformRows_nonneg, total := uniformRows_total Ω
      radius := fun _ _ _ => testRadius_pos _ _ _ _
      decay := reverse_decay N hn (by omega) hmn hs
      start := reversePsi_last m β
      first := reverse_first m hn hW hβ
      increasing := fun _ _ _ hij _ => reversePsi_antitone m hβ (Nat.sub_le_sub_left hij _)
      terminal := reverse_terminal hn hmn hβ hle
      describe := hdesc
      move := fun i hi hi' q => by
        obtain ⟨p,hp⟩ := hmove i hi hi' q
        exact ⟨p,fun j z _ => hp j z⟩ }
  have heq : T.saving = k.sP e β := by
    apply T.reverse _ _ (fun _ _ => rfl)
    intro i _
    change m - e-k.dP e (i+1) = _
    rw [XShape.dP, show levels m - (i+1) = levels m - 1 - i by omega]
    omega
  rw [← mass_joint_uniform]
  exact T.bound.trans_eq (by rw [heq]; rfl)

end SmoothedSDP.Lattice
