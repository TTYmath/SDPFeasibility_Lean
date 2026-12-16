import SmoothedSDP.YFirst
import SmoothedSDP.YResidual
import SmoothedSDP.KernelSplit
import SmoothedSDP.SelectedBounds

/-!
# The first matrix test on the actual SDP contacts

Fix a subspace before sampling the enlarged grid. The event below permits
any second draw, even one depending on all the rows of the first draw,
provided the resulting input is exceptional with the indicated projection.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Module
variable {n m N ℓ e H : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {s u : ℕ}
variable {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
variable {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}

def yContact (w : Contacts hA h₀ b dual N ℓ) (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (ξ : ℝ) (s u : ℕ) (U : ↥(badGrid hA h₀ b dual N ℓ)) : Prop :=
  selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true,s,e,u) ∧
    coefficientDist (directions (w U) true) (realRowSpace Q) ≤ (precisionBase N ^ s)⁻¹

def yProjected (w : Contacts hA h₀ b dual N ℓ)
    (Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ)
    (B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ)
    (ξ : ℝ) (s u : ℕ) (q : Fin m → Fin (triangleDim n) → ℝ)
    (x : Fin m → Fin (triangleDim n) → Fin H) : Prop :=
  ∃ U, yContact w Q ξ s u U ∧
    ∃ P : Fin m → Fin (triangleDim n - e) → ℝ, ∀ j k,
      Grid.entries (perturbed A U.val j) ((Fintype.equivFin _).symm k) =
        q j k + (x j k).val + (toReal B *ᵥ P j) k

private theorem shift_cancel {p d : ℕ} {B : Matrix (Fin p) (Fin d) ℝ}
    {v : Fin p → ℝ} (hv : Bᵀ *ᵥ v = 0) (x : Fin p → ℝ) (z : Fin d → ℝ) :
    (∑ i, (x i + (B *ᵥ z) i) * v i) = ∑ i, x i * v i := by
  change (x + B *ᵥ z) ⬝ᵥ v = x ⬝ᵥ v
  rw [add_dotProduct, dotProduct_comm (B *ᵥ z), dotProduct_mulVec,
    ← mulVec_transpose, hv, zero_dotProduct, add_zero]

theorem y_projected_bound (w : Contacts hA h₀ b dual N ℓ)
    (hQ : Function.Surjective Q.mulVec) (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B)
    (q : Fin m → Fin (triangleDim n) → ℝ)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hm : m ≤ n ^ 2)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) (hℓ : ℓ ≤ N)
    (hH : ((2 : ℝ) ^ ℓ) ^ (1 / 4 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * (2 : ℝ) ^ ℓ)
    (hbound : ∀ (U : Perturbation n m ℓ) j i k,
      |perturbed A U j i k| ≤ (2 : ℝ) ^ (N + 1)) :
    Grid.prob (yProjected (H := H) w Q B ξ s u q) ≤
      Real.exp (31 * (m : ℝ)) *
        (((2 : ℝ) ^ ℓ) ^ (-beta ((2 : ℝ) ^ ℓ) (true,s,e,u) - 4 / 100)) ^ (m - (e + 1)) := by
  classical
  have hw₁ : 1 < (2 : ℝ) ^ ℓ :=
    lt_of_lt_of_le (one_lt_pow₀ (by exact_mod_cast (show 1 < n by omega)) (by decide)) hw
  have hwN : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) hℓ
  by_cases h : ∃ U, yContact w Q ξ s u U
  · obtain ⟨U,hU,_⟩ := h
    have hs : 23 ≤ s := hU.precision_ge hn
    obtain ⟨hb,hb'⟩ := hU.beta_bounds hw₁
    refine (Grid.prob_mono ?_).trans
      (Multi.y_first (realRowSpace Q) (finrank_realRowSpace hQ) q b hn hnN
      (widths_le hm true) (Nat.pos_of_ne_zero (NeZero.ne m)) hw hwN hH hH' hs hb hb')
    rintro x ⟨T, ⟨ht,hd⟩, P, he⟩
    have hr := inv_nonneg.mpr (pow_nonneg (zero_lt_one.trans (precisionBase_gt_one N)).le s)
    obtain ⟨v₀,hv₀,hc⟩ := (coefficientDist_le_iff _ _ hr).mp hd
    refine ⟨v₀,hv₀,(w T).u,?_,directions (w T) true,directions_norm _ true,hc,
      ht.profile_sub22 hn hw₁ (widths_le hm) true⟩
    intro j
    have hs' : s ≤ n ^ 160 := ht.2.2.1
    have hu := (w T).y_residual (symmetric hA T.val) (hbound T.val) hn hnN hs hs' v₀ hc j
    simp_rw [he] at hu
    rw [shift_cancel (hB.orthogonal hv₀) (fun k => q j k + (x j k).val) (P j)] at hu
    exact hu
  · have hempty : yProjected (H := H) w Q B ξ s u q = fun _ => False := by
      funext x
      exact propext ⟨fun ⟨U,hU,_⟩ => h ⟨U,hU⟩, False.elim⟩
    rw [hempty, Grid.prob_eq_finset]
    simp only [Finset.filter_false, SmoothedSDP.prob, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end SmoothedSDP.Lattice
