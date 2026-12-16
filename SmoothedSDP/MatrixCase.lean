import SmoothedSDP.ContactClasses
import SmoothedSDP.MatrixGroups
import SmoothedSDP.ShapeSum

/-!
# The matrix case from the conditional second test

Construct the actual classes of Lemma 6, apply the first row test and
sum over the band sizes. Only the conditional estimate for a single
record remains as a probability hypothesis in the matrix case.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Real Finset
variable {n m N ℓ s e u C : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {w : Contacts hA h₀ b dual N ℓ}

/-- Equation (41) with the overhead for the minor choices and the
finite-row estimate included in the natural exponent C. -/
def SecondTest (w : Contacts hA h₀ b dual N ℓ) (ξ : ℝ) (C s e u : ℕ) : Prop :=
  let W := (2 : ℝ) ^ ℓ
  let β := beta W (true, s, e, u)
  ∀ (k : BandShape n m) (z : MatrixRecord n e), m < k.total →
    (∃ U, inClass w ξ s u k z U) →
    ∀ D, KernelBasis W z.2 D → ∀ V,
      Grid.prob (secondDrawEvent (badGrid hA h₀ b dual N ℓ) (inClass w ξ s u k z) D V) ≤
        k.secondRate e C W β

omit [NeZero n] in
/-- If there are no excess positions the required bound is automatic. -/
theorem short_core {Ω : Type} [Fintype Ω] (P : Ω → Prop) (k : BandShape n m)
    {β W : ℝ} (e C : ℕ) (hn : 1 ≤ n) (hw : 1 < W) (hβ : 0 ≤ β) (hk : k.total ≤ m) :
    Grid.prob P ≤ k.secondRate e C W β := by
  classical
  have hp : Grid.prob P ≤ 1 := by
    rw [Grid.prob_eq_finset,SmoothedSDP.prob]
    exact div_le_one_of_le₀ (by exact_mod_cast card_le_univ _) (by positivity)
  have hzero (i) (hi : i ∈ range (levels m)) : k.excess i = 0 := by
    have hh : coreSize n (k.k (i+1)) ≤ m :=
      (k.core_mono (show i+1 ≤ levels m from mem_range.mp hi)).trans hk
    unfold BandShape.excess
    omega
  refine hp.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast hn)) ?_)
  apply one_le_rpow hw.le
  rw [sum_eq_zero (fun i hi => by rw [hzero i hi,Nat.cast_zero,zero_mul]), sub_zero]
  positivity

theorem matrix_case (h : SecondTest w ξ C s e u)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hℓ : ℓ ≤ N)
    (hw : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000)
    (hB : 303 ≤ B) (hC : 121 + 2 * (C : ℝ) ≤ B)
    (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ (2 : ℝ) ^ ℓ) :
    MatrixTests w ξ B s e u := by
  let W := (2 : ℝ) ^ ℓ
  let β := beta W (true, s, e, u)
  have hw₀ : 0 < W := by unfold W; positivity
  by_cases hs : ∃ U, selected (directions (w U)) W ξ n N m (true, s, e, u)
  · obtain ⟨U,hU⟩ := hs
    obtain ⟨d,he⟩ := matrix_parameters (U := U) (w := w) hU hn hm hmn hnN hℓ hw hx hx'
    obtain ⟨L,hL,hcover⟩ := contact_catalogue w d
    let r := fun k : BandShape n m => k.secondRate e C W β
    let size := fun k : BandShape n m => k.classBound e W ξ β (sqrt u)
    refine matrix_tests_of_groups w univ L (inClass w ξ s u) r size ?_
      (fun k _ => hL k) ?_ ?_ ?_
    · intro X hX
      obtain ⟨k,z,hz,hc⟩ := hcover X hX
      exact ⟨k,mem_univ _,z,hz,hc⟩
    · intro k _
      unfold r BandShape.secondRate
      positivity
    · intro k _ z _ hz
      obtain ⟨X,hX⟩ := hz
      refine ⟨z.2,hX.2.1,hX.2.2.1,fun _ hy => hy.contact,?_⟩
      rcases lt_or_ge m k.total with hlong | hshort
      · exact h k z hlong ⟨X,hX⟩
      · exact fun _ _ _ => short_core _ k e C (by omega) d.one_lt d.cost_nonneg hshort
    · have hl : β ≤ m := d.low.trans
        (mul_le_of_le_one_left (by positivity) (by linarith only [hx']))
      exact shape_sum (C := C) univ r hn hm he d.height d.cost d.low hl hB hC hW
        (fun _ _ => le_rfl)
  · refine ⟨∅,fun _ _ => False, fun _ => 0, ?_, ?_, ?_⟩
    · exact fun U hU => (hs ⟨U,hU⟩).elim
    · intro i hi
      exact (notMem_empty _ hi).elim
    · rw [sum_empty, mul_zero, mul_zero]
      positivity

/-- The three estimates still needed in the main reduction. The matrix
estimate now refers solely to one conditional draw for a fixed record. -/
structure TestBounds (w : Contacts hA h₀ b dual N ℓ) (ξ B : ℝ) (C : ℕ) : Prop where
  translation : prob (part (badGrid hA h₀ b dual N ℓ)
    fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 360)
  vector : ∀ s e u, (false, s, e, u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    FixedX (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u
  matrix : ∀ s e u, (true, s, e, u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    SecondTest w ξ C s e u

theorem TestBounds.remaining (h : TestBounds w ξ B C)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hℓ : ℓ ≤ N)
    (hw : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000)
    (hB : 303 ≤ B) (hC : 121 + 2 * (C : ℝ) ≤ B)
    (hW : (n : ℝ) ^ (35 * (C + 1)) ≤ (2 : ℝ) ^ ℓ) :
    Remaining w ξ B :=
  ⟨h.translation,h.vector,fun s e u hu =>
    matrix_case (h.matrix s e u hu) hn hm hmn hnN hℓ hw hx hx' hB hC hW⟩

end SmoothedSDP.Lattice
