import SmoothedSDP.XRealize
import SmoothedSDP.VectorInverse

/-!
# The second probability estimate in Section 5

For a fixed first draw, the polynomial basis and the kernel left inverse
do not depend on the second draw. A common cap over the finite observation
space covers all successful fits without a union over continuous data.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Contact Scales MvPolynomial

variable {n m N ℓ s u e : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {w : Contacts hA h₀ b dual N ℓ}
variable {Q : Matrix (Fin e) (Fin m) ℤ} {B : Matrix (Fin m) (Fin (m - e)) ℤ}
variable {ξ : ℝ} {k : XShape n m}

private theorem finite_cap {Ω : Type} [Finite Ω] (F : Ω → Prop) (G : ℝ → Ω → Prop)
    (h : ∀ z, F z → ∃ r : ℝ, ∀ a ≥ r, G a z) :
    ∃ a, ∀ z, F z → G a z := by
  classical
  have h' : ∀ z, ∃ r : ℝ, F z → ∀ a ≥ r, G a z := by
    intro z
    by_cases hz : F z
    · obtain ⟨r,hr⟩ := h z hz
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun hf => (hz hf).elim⟩
  choose r hr using h'
  obtain ⟨a,ha⟩ := (Set.finite_range r).bddAbove
  exact ⟨a,fun z hz => hr z hz a (ha (Set.mem_range_self z))⟩

set_option maxHeartbeats 650000 in
-- The filtration is fixed at V while the fitted pivot matrices depend on the realized sample.
theorem vector_second (w : Contacts hA h₀ b dual N ℓ)
    (Q : Matrix (Fin e) (Fin m) ℤ) (B : Matrix (Fin m) (Fin (m - e)) ℤ)
    (ξ : ℝ) (s u : ℕ) (k : XShape n m)
    (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B) (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N) (hs : n ^ 100 ≤ s)
    (he : e < m) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ)
    (hβ : 0 ≤ beta ((2 : ℝ) ^ ℓ) (false, s, e, u))
    (hle : beta ((2 : ℝ) ^ ℓ) (false, s, e, u) ≤ m) (V : FirstDraw n m (2 ^ ℓ)) :
    Grid.prob (vectorDrawEvent (badGrid hA h₀ b dual N ℓ) (xRecord w Q ξ s u k) B V) ≤
      k.rateP e ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)) := by
  let V' := fun i => A i + firstRows V i
  let β := beta ((2 : ℝ) ^ ℓ) (false, s, e, u)
  have hV : ∀ j a c, |V' j a c| ≤ inputBudget N := firstRows_entry_bound hℓ hf V
  obtain ⟨δ,hδ,hd,_⟩ := hB.left_inverse
  obtain ⟨D,hD⟩ := XBasis.exists_fits k N s V' A₀ Q
  let goal := vectorDrawEvent (badGrid hA h₀ b dual N ℓ) (xRecord w Q ξ s u k) B V
  let hit := fun h => k.HitP N s ((2 : ℝ)^ℓ) (D.row k N s ℓ h V' b δ) β
  suffices ∃ h, ∀ z, goal z → hit h z by
    obtain ⟨h,hh⟩ := this
    exact (Grid.prob_mono hh).trans
      (D.hit_bound k N s ℓ h V' b δ hn hm hmn he hnN hmN hℓ hs hW hβ hle hV hd)
  apply finite_cap
  intro z hz
  obtain ⟨U,⟨hc,x₀,hx,_,_,herr,τ,⟨P⟩,hfit⟩,hreal,hpen⟩ :=
    vectorDrawEvent.pencil hz A hB
  have heq : xStar N s (perturbed A U.val) A₀ x₀ (w U).t = xStar N s V' A₀ x₀ (w U).t := by
    unfold xStar
    rw [hpen x₀ hx.mem]
  rw [heq] at herr P hfit
  obtain ⟨θ,hq,hu,hmat⟩ := hD x₀ (w U).t hx.mem τ P hfit.1
  refine ⟨max ‖θ‖ |eval θ D.q|⁻¹,fun h hh => ?_⟩
  have hm₂ : 2 ≤ m := by omega
  have ht : |(w U).u| ≤ contactScale N := by
    rw [abs_of_nonneg (w U).u_range.1]
    exact (w U).u_range.2
  obtain ⟨Y',hy,hr⟩ := D.realize P hfit hn hm₂ hmn hnN hmN hs hℓ
    (isHermitian_iff_isSymm.mp (w U).psd_Y.isHermitian) (w U).entry_bound herr ht hV hd
    hq hu hmat b hh
  refine ⟨_,hr,?_,?_⟩
  · intro l
    exact hc.fine_row hreal hnN hmN (stage_complement hn hm₂ hmn hs (i := 1) (levels_pos m))
      hV (vectorRows_entry_bound hℓ z) hδ hd (hy 0 (levels_pos m)) l
  · intro i hi l
    exact hc.fresh_row hn hm₂ hmn hnN hℓ hW (Nat.succ_pos i) hi (hy i hi) V' (δ l) (w U).u

end SmoothedSDP.Lattice
