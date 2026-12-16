import SmoothedSDP.HighCell
import SmoothedSDP.HighDecode
import SmoothedSDP.HighDecodeCross

/-!
# Recovery from the original array inequalities

The error tolerance is scaled by the two pivot denominators. The current
centers and digit are determined even when both outputs carry arbitrary
admissible future moves.
-/
noncomputable section
namespace SmoothedSDP.Translation
open Matrix
open scoped RealInnerProductSpace

variable {Ω : Type} {p d q i j : ℕ} {W H M R budget P : ℝ}
  {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {e x x' c c' : E p} {f y y' g g' : E d} {D D' X Y : ArrayZ p d}

/-- Both orders of (52), with J written as the second input minus the first. -/
def PairBounds (base : Ω → ArrayZ p d) (S : Finset Ω) (x : Ω → E p) (y : Ω → E d)
    (R : ℝ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, -(R ^ 10)⁻¹ ≤ matrixEval (base v - base u) (x v) (y u) ∧
    matrixEval (base v - base u) (x u) (y v) ≤ (R ^ 10)⁻¹

theorem PairBounds.swap {base : Ω → ArrayZ p d} {S : Finset Ω} {x : Ω → E p} {y : Ω → E d}
    (h : PairBounds base S x y R) :
    PairBounds (fun u => -(base u)ᵀ) S y x R := by
  intro u hu v hv
  obtain ⟨lo,hi⟩ := h u hu v hv
  simpa only [transpose_sub,neg_sub,neg_sub_neg] using cross_swap lo hi

theorem PairBounds.subset {base : Ω → ArrayZ p d} {S T : Finset Ω}
    {x : Ω → E p} {y : Ω → E d} (h : PairBounds base S x y R)
    (ht : T ⊆ S) : PairBounds base T x y R :=
  fun u hu v hv => h u (ht hu) v (ht hv)

theorem recover_cell (hr : 0 < R) (rd : Room d H M)
    (hP : 0 ≤ P) (hsize : P * ((d : ℝ) + 1) ≤ H)
    (hu : Oriented L K H M R e f q x y) (hv : Oriented L K H M R e f q x' y')
    (hc : HitCenter W H (q : ℝ) budget L (unitDir L e x) c)
    (hc' : HitCenter W H (q : ℝ) budget L (unitDir L e x') c')
    (hg : GridCenter W H (q : ℝ) budget K (unitDir K f y) g)
    (hg' : GridCenter W H (q : ℝ) budget K (unitDir K f y') g')
    (hgrid : Grid H (H ^ 14 * (q : ℝ))⁻¹ (unitDir K f y) (unitDir K f y') g g')
    (hD : Rounded L K H M e c f g q i D) (hD' : Rounded L K H M e c' f g' q j D')
    (hX : Steered (hitNext W L q c) (gridNext W K (H ^ 14 * q)⁻¹ g) (P * H ^ 96) X)
    (hY : Steered (hitNext W L q c') (gridNext W K (H ^ 14 * q)⁻¹ g') (P * H ^ 96) Y)
    (lo : -(R ^ 10)⁻¹ ≤ matrixEval (D + X - (D' + Y)) x' y)
    (hi : matrixEval (D + X - (D' + Y)) x y' ≤ (R ^ 10)⁻¹) :
    c = c' ∧ g = g' ∧ i = j := by
  obtain ⟨hd,Δ,hΔ,herr⟩ := hD
  obtain ⟨hd',Δ',hΔ',herr'⟩ := hD'
  have hJ := (hd.add (hX.mono hc.sub hg.sub le_rfl)).sub
    (hd'.add (hY.mono hc'.sub hg'.sub le_rfl))
  obtain ⟨hlo,hhi⟩ := decode_normalized hr hJ hu.left.denom hv.left.denom
    hu.right.denom hv.right.denom (show unitDir L e x = _ from rfl)
    (show unitDir L e x' = _ from rfl) (show unitDir K f y = _ from rfl)
    (show unitDir K f y' = _ from rfl) lo hi
  have hq : 0 < q := by exact_mod_cast (show (1:ℝ) ≤ q from hc.pos)
  have hx := hc.cell
  have hx' := hc'.cell
  have hy := hg.cell rd hq
  have hy' := hg'.cell rd hq
  have hd₁ := (herr _ hx _ hy).1
  have hd₂ := (herr' _ hx' _ hy').1
  refine (step_recover (j := (i:ℤ)) (j' := (j:ℤ)) hc.large
    (centerWidth_pos hc.large hc.pos) hu.err hP (Nat.cast_nonneg _) hsize
    (hu.left.pair hr) (hv.left.pair hr) (hu.right.pair hr) (hv.right.pair hr)
    hc.close hc'.close (hc.gap hc') hgrid hc.small hc'.small hg.small hg'.small
    ?_ hX hY ?_ ?_ hd₁ hd₂ ?_ ?_ hlo hhi).imp_right (fun h =>
      ⟨h.1,Int.natCast_inj.mp h.2⟩)
  · rintro rfl rfl
    exact ⟨rfl,rfl⟩
  · push_cast
    exact hΔ
  · push_cast
    exact hΔ'
  · rintro rfl rfl
    exact ⟨(herr _ hx' _ hy).2,(herr _ hx _ hy').2⟩
  · rintro rfl rfl
    exact ⟨(herr' _ hx' _ hy).2,(herr' _ hx _ hy').2⟩

end SmoothedSDP.Translation
