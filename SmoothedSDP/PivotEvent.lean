import SmoothedSDP.BandErrors
import SmoothedSDP.CoreSplit
import SmoothedSDP.CoreMinor
import SmoothedSDP.SelectedFresh

/-!
# Residuals on a fixed set of columns of the independent second draw

For a fixed minor, the center uses only columns outside the selected set.
The parameters in the event can still depend on the whole draw.
-/
noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Sign Contact Scales Finset

variable {n m e ℓ s N u d : ℕ}
abbrev Positions (k : BandShape n m) := Core n (k.k (levels m))
abbrev ColIndex (n e : ℕ) := Fin (triangleDim n - e) ⊕ Fin e
abbrev Draw (m d ℓ : ℕ) := Fin m → Fin d → Fin (secondWidth (2 ^ ℓ))

def columnValues (P : Draw m d ℓ) (x : Fin m → ℝ) (j : Fin d) :=
  ∑ i, ((P i j).val : ℝ) * x i

def minorCenter (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (k : BandShape n m) (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ)
    (V : FirstDraw n m (2 ^ ℓ)) (f : Positions k ↪ Fin d ⊕ Fin e) (P : Draw m d ℓ)
    (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ) : Positions k → ℝ :=
  coreMap _ L (t • A₀ + pencil (fun i => A i + firstRows V i) x) +
    (coreOp _ L * toReal B) *ᵥ omitCols f (columnValues P x)

theorem minorCenter_congr (A₀ : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (k : BandShape n m)
    (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (V : FirstDraw n m (2 ^ ℓ))
    (f : Positions k ↪ Fin d ⊕ Fin e) {P P' : Draw m d ℓ}
    (h : ∀ j, j ∉ selectedCols f → ∀ i, P i j = P' i j)
    (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin m → ℝ) (t : ℝ) :
    minorCenter A₀ A k B V f P L x t = minorCenter A₀ A k B V f P' L x t := by
  have he : omitCols f (columnValues P x) = omitCols f (columnValues P' x) := by
    apply omitCols_congr
    intro j hj
    simp only [columnValues,h j hj]
  unfold minorCenter
  rw [he]

/-- The event for a fixed minor in (47). Its definition involves no
original sample, contact selection function or exceptional set. -/
def PivotEvent (A₀ : Matrix (Fin n) (Fin n) ℝ) (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (N s u : ℕ) (k : BandShape n m) (z : MatrixRecord n e)
    (B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ)
    (T : Matrix (Fin (triangleDim n)) (ColIndex n e) ℝ)
    (V : FirstDraw n m (2 ^ ℓ)) (f : Positions k ↪ ColIndex n e)
    (P : Draw m (triangleDim n - e) ℓ) : Prop :=
  ∃ v₀ ∈ realRowSpace z.2, (∀ j, |v₀ j| ≤ 3) ∧
    let r := labelRadius N s
    let H := fromCoords v₀ + (2 * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
    H.PosDef ∧ (H - r • 1).PosSemidef ∧
    ∃ L : Matrix (Fin n) (Fin n) ℝ,
      H = L * diagonal (pivotValue H z.1) * Lᵀ ∧
      (∀ i, L (z.1 i) i = 1) ∧ (∀ i j, i < j → L (z.1 i) j = 0) ∧
      (∀ i j, |L i j| ≤ 1) ∧
      let D := (coreOp (k.k (levels m)) L * T).submatrix id f
      GoodMinor n N D ∧
      ∃ (x : Fin m → ℝ) (t : ℝ) (η : Positions k → ℝ),
        ‖x‖ = 1 ∧ (0 ≤ t ∧ t ≤ contactScale N) ∧ BandErrors k N s 0 η ∧
        let g := minorCenter A₀ A k B V f P L x t
        (∀ a, |postInv D (pickCols f (columnValues P x)) g η a| ≤ testRadius N s m 0) ∧
        ∀ i < levels m, ∀ a j, f a = Sum.inl j →
          Grid.prob (fun y : Fin m → Fin (secondWidth (2 ^ ℓ)) =>
            |postInv D (pickCols f (fun _ => ∑ l, ((y l).val : ℝ) * x l)) g η a| ≤
              4 * testRadius N s m i) ≤
            ((2 : ℝ) ^ ℓ) ^ (-psi (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (depth m) (i + 1))

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}
variable {k : BandShape n m} {z : MatrixRecord n e}
variable {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}
variable {T : Matrix (Fin (triangleDim n)) (ColIndex n e) ℝ}

private theorem projection_bound {U : ↥(badGrid hA h₀ b dual N ℓ)}
    {v₀ : Fin (triangleDim n) → ℝ}
    (hp : CoefficientProjection z.2 (matrixCoords (w U).Y) v₀ (labelRadius N s)) :
    ∀ j, |v₀ j| ≤ 3 := by
  intro j
  have hr : labelRadius N s ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (precisionBase_gt_one N).le)
  have hq := (single_le_sum
    (fun i _ => sq_nonneg (matrixCoords (w U).Y i - v₀ i)) (mem_univ j)).trans hp.error
  have h₁ : |matrixCoords (w U).Y j - v₀ j| ≤ labelRadius N s := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨(labelRadius_pos _ _).le,hq⟩
  have h₂ : |matrixCoords (w U).Y j| ≤ 2 := directions_entry (w U) true j
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁, abs_le.mp h₂])

/-- The deterministic reduction of the second draw to a union over
ordered choices of columns, including the finest and fresh tests. -/
theorem secondDrawEvent.pivot_event {V : FirstDraw n m (2 ^ ℓ)}
    {P : Draw m (triangleDim n - e) ℓ}
    (h : secondDrawEvent (badGrid hA h₀ b dual N ℓ) (inClass w ξ s u k z) B V P)
    (hT : Completes (e := e) B T)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hmN : m ≤ N)
    (hℓ : ℓ ≤ N) (hA₀ : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hf : ∀ l i j, |A l i j| ≤ (2 : ℝ) ^ N)
    (hW : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hξ : ξ ≤ 1 / 1000) :
    ∃ f, PivotEvent A₀ A N s u k z B T V f P := by
  obtain ⟨U,hU,hcore⟩ := h.core_split
  obtain ⟨v₀,hp,hpd,hlo,_,_,L,M,hfac,hd,hu,hL,_,hML,hM,hpos⟩ :=
    hU.lifted hn hm hmn hnN hmN hℓ hA₀ hf
  obtain ⟨f,hD,_,_⟩ := hT.core_minor (by omega : 2 ≤ n) hnN (k.bounded (levels m)) hML hM
  let D := (coreOp (k.k (levels m)) L * T).submatrix id f
  let g := minorCenter A₀ A k B V f P L (w U).x (w U).t
  let c := pickCols f (columnValues P (w U).x)
  have heq : coreMap (k.k (levels m)) L
      ((w U).t • A₀ + pencil (perturbed A U.val) (w U).x) = g + D *ᵥ c := by
    have hz := selected_cols (coreOp (k.k (levels m)) L * T) f (columnValues P (w U).x)
    rw [hT.restrict] at hz
    rw [hcore]
    unfold g minorCenter D c
    rw [add_assoc, ← hz]
    rfl
  rw [heq] at hpos
  obtain ⟨η,hη,hfin⟩ := finest_post k (x := c) (g := g) hD hn hm hmn hnN hU.1.2.1 hpos
  refine ⟨f,v₀,hp.mem,projection_bound (w := w) (U := U) (z := z) hp,hpd,hlo,
    L,hfac,hd,hu,hL,hD,(w U).x,(w U).t,η,(w U).norm_x,(w U).t_range,hη,hfin,?_⟩
  intro i hi a j hj
  exact hU.selected_fresh hn hm hmn hnN hℓ hW hξ hi f D g η a j hj

end SmoothedSDP.Lattice
