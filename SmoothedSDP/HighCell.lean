import SmoothedSDP.HighDirection
import SmoothedSDP.HighRound
import SmoothedSDP.HighMove
import SmoothedSDP.HighScaleStep
import SmoothedSDP.HighScaleBounds

/-!
# Rounding uniformly on each pair of centers

A single representative supplies short spanning vectors. Their pairings
stay small throughout both cells, even for arguments from different
inputs. The integer displacement is chosen once per cell and digit.
-/

noncomputable section
namespace SmoothedSDP.Translation
open Matrix
open scoped RealInnerProductSpace

variable {p d q : ℕ} {H W R M budget : ℝ} {L : Submodule ℝ (E p)} {K : Submodule ℝ (E d)}
  {e x c : E p} {f y g : E d}

def cell (H : ℝ) (q : ℕ) (c : E p) : Set (E p) :=
  {a | ‖a - c‖ ≤ H * (H ^ 14 * q)⁻¹}

theorem HitCenter.cell {a : E p} (hc : HitCenter W H (q : ℝ) budget L a c) :
    a ∈ Translation.cell H q c := by
  have hh : 1 ≤ H := by linarith [hc.large]
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hh)).trans
    (hc.close.trans (le_mul_of_one_le_left (centerWidth_pos hc.large hc.pos).le hh))

theorem GridCenter.cell {b : E d} (hg : GridCenter W H (q : ℝ) budget K b g)
    (rd : Room d H M) (hq : 0 < q) : b ∈ Translation.cell H q g := by
  have hk := centerWidth_pos rd.large (by exact_mod_cast hq : 1 ≤ (q:ℝ))
  exact hg.close.trans ((half_le_self (mul_nonneg (Nat.cast_nonneg _) hk.le)).trans
    (mul_le_mul_of_nonneg_right (by linarith [rd.grid]) hk.le))

theorem Direction.span_cell (h : Direction L H M R e x q)
    (hl : Available W budget L) (hw : H = W ^ (1 / 100 : ℝ))
    (rp : Room p H M) (hr : 0 < R) (hq : 0 < q) (hc : unitDir L e x ∈ cell H q c) :
    ∃ r ≤ p, ∃ v : Fin r → Fin p → ℤ, Submodule.span ℝ (Set.range (eu ∘ v)) = L ∧
      (∀ i, ‖eu (v i)‖ ≤ M * H ^ 29) ∧
      ∀ a ∈ cell H q c, ∀ i, |⟪a, eu (v i)⟫| ≤ M * H ^ 31 / q := by
  have hh := rp.large
  have h₀ : 0 < H := by linarith
  have h₁ : 1 ≤ H := by linarith
  have he : 2 * p * (1 + ‖e‖) ≤ H ^ 4 := by
    refine le_trans ?_ rp.short
    gcongr
    exact h.size
  obtain ⟨r,hp,v,hv,h₁',h₂⟩ := least_span hl hw hh rp.pos hq h.pivot h.integral
    (unitDir_mem _ _ _) (h.pair hr) (h.norm hr) he h.minimal
  refine ⟨r,hp,v,hv,fun i => (h₁' i).trans ?_,?_⟩
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [rp.span,sq_nonneg (p : ℝ)]) (by positivity)
  intro a ha i
  let k := (H ^ 14 * (q:ℝ))⁻¹
  have hdist : ‖a - unitDir L e x‖ ≤ H * k + H * k :=
    (norm_sub_le_norm_sub_add_norm_sub a c _).trans (add_le_add ha (by rw [norm_sub_rev]; exact hc))
  have hs := (abs_real_inner_le_norm (a - unitDir L e x) (eu (v i))).trans
    (mul_le_mul hdist (h₁' i) (norm_nonneg _) (by unfold k; positivity))
  rw [inner_sub_left] at hs
  have hu : (H * k + H * k) * (3 * ((p : ℝ)^2 * H^29)) ≤
      6 * ((p : ℝ)^2 * (H^31 / q)) := by
    rw [show (H * k + H * k) * (3 * ((p : ℝ)^2 * H^29)) =
        6 * ((p : ℝ)^2 * (H^16 / q)) by unfold k; field_simp; ring]
    gcongr
    norm_num
  have ht := (abs_le.mp (hs.trans hu)).2
  have ht' := (abs_le.mp (hs.trans hu)).1
  have hu' := mul_le_mul_of_nonneg_right rp.span (by positivity : 0 ≤ H^31 / (q:ℝ))
  rw [mul_div_assoc]
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (h₂ i),ht,ht',hu']

/-- All the estimates attached to an integer move at fixed centers. -/
def Rounded (L : Submodule ℝ (E p)) (K : Submodule ℝ (E d))
    (H M : ℝ) (e c : E p) (f g : E d) (q j : ℕ) (D : ArrayZ p d) : Prop :=
  let k := (H ^ 14 * (q:ℝ))⁻¹
  Steered L K (10 * M ^ 2 * H ^ 96) D ∧
  ∃ Δ : E p →ₗ[ℝ] E d →ₗ[ℝ] ℝ,
    (∀ a b, matrixEval D a b = pairing H e c f g (H ^ 100 * k ^ 2 * (j:ℝ)) Δ a b) ∧
    ∀ a ∈ cell H q c, ∀ b ∈ cell H q g, Controlled Δ a b (H ^ 75 * k) (H ^ 75 * k) ∧
      |Δ a b| ≤ H ^ 91 * k ^ 2

theorem Oriented.round (h : Oriented L K H M R e f q x y)
    (hl : Available W budget L) (hk : Available W budget K) (hw : H = W ^ (1 / 100 : ℝ))
    (rp : Room p H M) (rd : Room d H M) (hprod : (p : ℝ) * d * M ^ 2 ≤ H)
    (hr : 0 < R) (hq : 0 < q)
    (hc : HitCenter W H (q : ℝ) budget L (unitDir L e x) c)
    (hg : GridCenter W H (q : ℝ) budget K (unitDir K f y) g)
    (j : Fin ⌈H ^ 18 * (q : ℝ) ^ 2⌉₊) :
    ∃ D, Rounded L K H M e c f g q j.val D := by
  obtain ⟨r,hrp,v,hv,hv₁,hv₂⟩ := h.left.span_cell hl hw rp hr hq hc.cell
  obtain ⟨s,hsd,w,hw',hw₁,hw₂⟩ := h.right.span_cell hk hw rd hr hq (hg.cell rd hq)
  have hH : 0 < H := by linarith [rp.large]
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hrs : (r:ℝ) * s * M^2 ≤ H := by
    refine le_trans ?_ hprod
    gcongr
  let t := H ^ 100 * ((H ^ 14 * (q:ℝ))⁻¹)^2 * (j.val:ℝ)
  obtain ⟨D,Δ,hd₁,hd₂,hD,hΔ,hu⟩ := round_translation v w hv hw' t h.left.pivot hc.mem
    h.right.pivot hg.mem (cell H q c) (cell H q g) rp.large hq' rfl
    (zero_le_one.trans rp.scale) hrs hv₁ hw₁ hv₂ hw₂
  have ht : |t| ≤ H^90 := by
    rw [abs_of_nonneg (show 0 ≤ t by unfold t; positivity)]
    unfold t
    rw [spacing_eq hH]
    have hj : (j.val:ℝ) < H^18 * (q:ℝ)^2 := Nat.lt_ceil.mp j.isLt
    refine (mul_le_mul_of_nonneg_left hj.le (by positivity : 0 ≤ H^72 / (q:ℝ)^2)).trans_eq ?_
    field_simp
  exact ⟨D,⟨hd₁,hd₂,translation_bound rp.large rp.scale h.left.size hc.size h.right.size
    hg.size ht hD hΔ⟩,Δ,hD,hu⟩

end SmoothedSDP.Translation
