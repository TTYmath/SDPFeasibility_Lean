import SmoothedSDP.VectorModel

/-!
# One common parameter box for all successful first draws
-/

noncomputable section
namespace SmoothedSDP.Lattice.VTest.Model
open MvPolynomial Multi Scales

variable {n m e H N s : ℕ} {k : XShape n m} {W β : ℝ}

def Observed (M : Model k e) (N s : ℕ) (W β : ℝ) (Z : Fin k.H → Digit m H)
    (θ : Fin (e + 1) → ℝ) : Prop :=
  eval θ M.den ≠ 0 ∧
  (∃ y : Kept k (levels m) → ℝ, (∀ p, |y p| ≤ bound k N s (levels m) p) ∧
    ∀ a, |(∑ j, ((Z a j).val : ℝ) * vectorX M.Q θ j) - M.offset θ y a| ≤
      xFirstRadius N s m (levels m)) ∧
  ∀ i, 1 ≤ i → i ≤ levels m → ∀ c : ℝ, Grid.prob (fun z : Digit m H =>
    |(∑ j, ((z j).val : ℝ) * vectorX M.Q θ j) - c| ≤ 4 * xFirstRadius N s m i) ≤
      W ^ (-phi β (depth m) i)

theorem probability [Nonempty (Digit m H)] (M : Model k e)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N)
    (hs : n ^ 100 ≤ s) (hW : (n : ℝ) ^ 1000 ≤ W) (hWN : W ≤ (2 : ℝ) ^ N)
    (hβ : 0 ≤ β) (hle : β ≤ m) (P : (Fin k.H → Digit m H) → Prop)
    (hP : ∀ Z, P Z → ∃ θ, M.Observed N s W β Z θ) :
    Grid.prob P ≤ k.rateV e W β := by
  classical
  choose θ hθ using fun Z : {Z // P Z} => hP Z.val Z.property
  obtain ⟨h,hh⟩ := (Set.finite_range (fun Z => max ‖θ Z‖ |eval (θ Z) M.den|⁻¹)).bddAbove
  have hw : 1 ≤ W := one_le_two.trans (reverse_base hn hW)
  refine le_trans ?_ (x_first_uniform k (M.test N s H h) hn hm hmn hs hW hβ hle
    (fun _ _ _ hd => M.describe N s H h hn hmn hd)
    (fun _ hi hiL => M.move N s H h hn (by omega) hmn hnN hs hw hWN hi hiL))
  apply Grid.prob_mono
  intro Z hZ
  let t : {Z // P Z} := ⟨Z,hZ⟩
  obtain ⟨hd,⟨y,hy,ha⟩,hf⟩ := hθ t
  have hmax : max ‖θ t‖ |eval (θ t) M.den|⁻¹ ≤ h := hh ⟨t,rfl⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hmax
  have he (j) : |θ t j| ≤ h := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans h₁
  refine ⟨⟨(θ t,y), M.guard_of h hd h₂, he, hy⟩,ha,?_⟩
  intro a i hi hiL
  unfold uniformRows
  rw [mass_uniform]
  exact hf i hi hiL (M.offset (θ t) y a)

end SmoothedSDP.Lattice.VTest.Model
