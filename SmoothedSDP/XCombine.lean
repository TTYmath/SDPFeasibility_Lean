import SmoothedSDP.XCatalogue
import SmoothedSDP.XCombineRates
import SmoothedSDP.XGeometry
import SmoothedSDP.XSharp
import SmoothedSDP.VectorProduct

/-!
# Fixed-subspace estimate from the two vector tests

Choose an integer basis and a kernel basis once for the fixed space.
The catalogue covers the event of projected contacts. For each record
the two estimates apply with the same kernel basis.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Matrix Finset Contact Real

private theorem bound_nonempty_part {Ω : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
    {f : ↥S → Prop} {r : ℝ} (hr : 0 ≤ r)
    (h : (∃ U, f U) → prob (part S f) ≤ r) : prob (part S f) ≤ r := by
  classical
  rcases (part S f).eq_empty_or_nonempty with he | ⟨z, hz⟩
  · rwa [he, prob, card_empty, Nat.cast_zero, zero_div]
  obtain ⟨U, hU, _⟩ := mem_image.mp hz
  exact h ⟨U, (mem_filter.mp hU).2⟩

private theorem bound_union_part {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {S : Finset Ω}
    {f : ↥S → Prop} (I : Finset ι) (F : ι → ↥S → Prop) (r : ι → ℝ)
    (hc : ∀ U, f U → ∃ i ∈ I, F i U)
    (h : ∀ i ∈ I, prob (part S (F i)) ≤ r i) :
    prob (part S f) ≤ ∑ i ∈ I, r i := by
  classical
  have hcov : part S f ⊆ ∅ ∪ I.biUnion (fun i => part S (F i)) := by
    intro z hz
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hz
    obtain ⟨i, hi, hF⟩ := hc U (mem_filter.mp hU).2
    exact mem_union_right _ (mem_biUnion.mpr ⟨i, hi, mem_part U hF⟩)
  refine (prob_union_bound hcov).trans ?_
  rw [show prob (∅ : Finset Ω) = 0 by simp [prob], zero_add]
  exact sum_le_sum h

variable {n m s e u ℓ N : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ j, (A j).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ}

private theorem x_record_cover {w : Contacts hA h₀ b dual N ℓ}
    {Q : Matrix (Fin e) (Fin m) ℤ} {D : Matrix (Fin m) (Fin (m - e)) ℤ}
    (hQ : Function.Surjective Q.mulVec) (hD : KernelBasis ((2 : ℝ) ^ ℓ) Q D)
    (hn : 3 ≤ n) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (I : Finset (XShape n m)) (hc : ∀ H : Matrix (Fin n) (Fin n) ℝ, H.PosDef →
      ∃ k ∈ I, ∃ τ, Nonempty (XPivot H τ) ∧ k.Fits N s H τ) :
    ∀ U, xContact w Q ξ s u U → ∃ k ∈ I, xRecord w Q ξ s u k U := by
  intro U h
  have heq : perturbed A U.val = Grid.shiftRows (perturbed A U.val) (toReal D) 0 := by
    funext i
    simp [Grid.shiftRows]
  obtain ⟨x₀, hp, hx, hz, _, hb, herr⟩ := h.geometry hQ hD heq hn hnN hmN hℓ hA₀ hf
  obtain ⟨k, hk, hfit⟩ := hc _ hz
  exact ⟨k, hk, h, x₀, hp, hx, hb, herr, hfit⟩

/-- Combining the two conditional estimates at a fixed rational space.
No union over the choice of lattice or kernel basis is needed. -/
theorem fixed_x_from_tests (w : Contacts hA h₀ b dual N ℓ) (s e u : ℕ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hdim : m < n * (n + 1) / 2)
    (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N) (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) (hB : 200000 ≤ B)
    (first : ∀ (Q : Matrix (Fin e) (Fin m) ℤ) (D : Matrix (Fin m) (Fin (m - e)) ℤ)
        (k : XShape n m), (∃ U, xRecord w Q ξ s u k U) → KernelBasis ((2 : ℝ) ^ ℓ) Q D →
      ∀ V₀, Grid.prob (vectorFirstEvent _ (xRecord w Q ξ s u k) D k.loc V₀) ≤
        k.rateV e ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (false, s, e, u)))
    (second : ∀ (Q : Matrix (Fin e) (Fin m) ℤ) (D : Matrix (Fin m) (Fin (m - e)) ℤ)
        (k : XShape n m), (∃ U, xRecord w Q ξ s u k U) → KernelBasis ((2 : ℝ) ^ ℓ) Q D →
      ∀ V, Grid.prob (vectorDrawEvent _ (xRecord w Q ξ s u k) D V) ≤
        k.rateP e ((2 : ℝ) ^ ℓ) (beta ((2 : ℝ) ^ ℓ) (false, s, e, u))) :
    FixedXGain (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u := by
  intro V hv heq hd
  obtain ⟨j, Q, hQ, hj, hV, _⟩ := rational_space V hv
  have hje : j = e := hj.trans heq
  clear hj
  subst j
  have hv' : V = realRowSpace Q := Submodule.ext hV
  rw [hv', spaceHeight_realRowSpace hQ] at hd
  rw [hv']
  let S := badGrid hA h₀ b dual N ℓ
  let W := (2 : ℝ) ^ ℓ
  let β := beta W (false, s, e, u)
  change prob (part S (xContact w Q ξ s u)) ≤
    (n : ℝ) ^ ((B - 18) * e * m) * W ^ (-β * m - 3 / 100 * m + (B - 1) * β * e)
  have hW : 1 ≤ W := one_le_pow₀ one_le_two
  have hW₀ := zero_lt_one.trans_le hW
  refine bound_nonempty_part (by positivity) ?_
  rintro ⟨U, hU⟩
  have hmT : m ≤ triangleDim n := by
    rw [triangleDim, Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel,
      Nat.mul_comm]
    exact hdim.le
  have hmn : m ≤ n ^ 2 := hmT.trans (widths_le (Nat.zero_le _) true)
  obtain ⟨hs, _, he, _, hβ, _, _, hle⟩ := hU.parameters hξ
  obtain ⟨D, hD⟩ := hU.kernel hQ hd (by omega) hmn hw
  obtain ⟨I, hI, hc⟩ := x_catalogue N hn hm hmT hs
  refine le_trans ?_ (sum_x_rates I hI hn hm hmn he hW hβ hle hB)
  refine bound_union_part I (xRecord w Q ξ s u) _
    (x_record_cover hQ hD hn hnN hmN hℓ hA₀ hf I hc) ?_
  intro k _
  have hP : 0 ≤ k.rateP e W β := by unfold XShape.rateP Multi.overhead; positivity
  have hV' : 0 ≤ k.rateV e W β := by unfold XShape.rateV Multi.overhead; positivity
  refine bound_nonempty_part (mul_nonneg zero_le_two (mul_nonneg hV' hP)) fun hex => ?_
  exact fixed_x_product hD (by omega) hmn hw S (xRecord w Q ξ s u k) k.loc hP
    (first Q D k hex hD) (second Q D k hex hD)

end SmoothedSDP.Lattice
