import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import SmoothedSDP.Sign
import Mathlib.Topology.Sion
import Mathlib.Analysis.Matrix.Normed

/-! Minimax, normalization and ordered-pair inequalities from Appendix A.2.
The bounds on the input coefficients and precision are explicit hypotheses. -/

namespace SmoothedSDP.Contact
open Matrix SmoothedSDP.Sign
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {ι n : Type*} [Fintype ι] [Fintype n]

theorem entryNorm_le_trace {Y : Matrix n n ℝ} (h : Y.PosSemidef) :
    ‖Y‖ ≤ Y.trace := by
  obtain ⟨k, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp h
  rw [trace_sum]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [trace_vecMulVec, star_trivial]
  have hp (j) : v i j * v i j ≤ (v i ⬝ᵥ v i) :=
    Finset.single_le_sum (f := fun j => v i j * v i j)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [Matrix.norm_le_iff (by simpa using dotProduct_self_star_nonneg (v i))]
  intro j l
  rw [Real.norm_eq_abs, vecMulVec_apply, abs_le]
  constructor <;> nlinarith [hp j, hp l, sq_nonneg (v i j + v i l), sq_nonneg (v i j - v i l)]

private def states (n : Type*) [Fintype n] (dual : Prop) : Set (Matrix n n ℝ × ℝ) :=
  {p | p.1.PosSemidef ∧ 0 ≤ p.2 ∧ p.1.trace + p.2 = 1 ∧ (dual → p.2 = 0)}

private def box (ι : Type*) [Fintype ι] (dual : Prop) : Set (ℝ × (ι → ℝ)) :=
  {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.1 ∧ (¬dual → z.1 = 0)}

private theorem states_convex (dual : Prop) : Convex ℝ (states n dual) := by
  rintro ⟨X,u⟩ ⟨hX, hu, hx, hx'⟩ ⟨Y,v⟩ ⟨hY, hv, hy, hy'⟩ a b ha hb hab
  refine ⟨(hX.smul ha).add (hY.smul hb), add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv),
    ?_, ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, trace_add,
      trace_smul, smul_eq_mul]
    dsimp at hx hy
    linarith [congrArg (a * ·) hx, congrArg (b * ·) hy]
  · intro h
    simp [show u = 0 from hx' h, show v = 0 from hy' h]

private theorem states_compact (dual : Prop) : IsCompact (states n dual) := by
  have hc : IsClosed {p : Matrix n n ℝ × ℝ | p.1.PosSemidef} := by
    simp_rw [posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.setOf_and, Set.setOf_forall]
    exact (isClosed_eq continuous_fst.matrix_conjTranspose continuous_fst).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const
        (continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)))
  have hclosed : IsClosed (states n dual) := by
    unfold states
    simp only [Set.setOf_and, Set.setOf_forall]
    exact hc.inter ((isClosed_le continuous_const continuous_snd).inter
      ((isClosed_eq (continuous_fst.matrix_trace.add continuous_snd) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_eq continuous_snd continuous_const)))
  refine (isCompact_closedBall 0 1).of_isClosed_subset hclosed ?_
  rintro p ⟨hp, hu, htr, _⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg hu, max_le_iff]
  constructor <;> linarith [entryNorm_le_trace hp, hp.trace_nonneg]

private theorem box_convex (dual : Prop) : Convex ℝ (box ι dual) := by
  rintro z ⟨hz, ht, ht'⟩ w ⟨hw, hs, hs'⟩ a b ha hb hab
  refine ⟨?_, add_nonneg (mul_nonneg ha ht) (mul_nonneg hb hs), ?_⟩
  · rw [← mem_closedBall_zero_iff]
    exact convex_closedBall _ _ (mem_closedBall_zero_iff.mpr hz)
      (mem_closedBall_zero_iff.mpr hw) ha hb hab
  · intro h
    simp [ht' h, hs' h]

private theorem box_compact (dual : Prop) : IsCompact (box ι dual) := by
  unfold box
  simp only [Set.setOf_and, Set.setOf_forall, ← mem_closedBall_zero_iff]
  exact (isCompact_closedBall 0 1).inter_right ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_iInter fun _ => isClosed_eq continuous_fst continuous_const))

private def payoff (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (b : ι → ℝ)
    (p : Matrix n n ℝ × ℝ) (z : ℝ × (ι → ℝ)) : ℝ :=
  ((z.1 • B + pencil A z.2) * p.1).trace - p.2 * (z.2 ⬝ᵥ b)

variable [Nonempty n] [DecidableEq n] {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ}
  {b : ι → ℝ} {ε : ℝ}

omit [DecidableEq n] in
private theorem states_nonempty (dual : Prop) : (states n dual).Nonempty := by
  classical
  let i := Classical.arbitrary n
  refine ⟨(diagonal (Pi.single i (1 : ℝ)), 0), ?_, le_rfl, ?_, fun _ => rfl⟩
  · apply posSemidef_diagonal_iff.mpr
    intro j
    rw [Pi.single_apply]; split <;> simp
  · simp [Pi.single_apply]

omit [Fintype n] [Nonempty n] [DecidableEq n] in
private theorem pencil_add (A : ι → Matrix n n ℝ) (x y : ι → ℝ) :
    pencil A (x + y) = pencil A x + pencil A y := by
  simp only [pencil, Pi.add_apply, add_smul, Finset.sum_add_distrib]

omit [Nonempty n] [DecidableEq n] in
private theorem payoff_smul (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (b : ι → ℝ)
    (p : Matrix n n ℝ × ℝ) (z : ℝ × (ι → ℝ)) (c : ℝ) :
    payoff A B b p (c • z) = c * payoff A B b p z := by
  simp only [payoff, Prod.smul_fst, Prod.smul_snd, pencil_smul, smul_dotProduct, smul_eq_mul,
    mul_smul, ← smul_add, Matrix.smul_mul, trace_smul]
  ring

omit [DecidableEq n] in
private theorem minimax (dual : Prop) (he : 0 ≤ ε)
    (hbound : ∀ (z : ℝ × (ι → ℝ)), z ∈ box ι dual → ‖z‖ = 1 → ∀ r : ℝ,
      (∀ p ∈ states n dual, r ≤ payoff A B b p z) → r ≤ ε) :
    ∃ p ∈ states n dual, ∀ z ∈ box ι dual, payoff A B b p z ≤ ε := by
  have ha : ∃ p ∈ states n dual, ∃ z ∈ box ι dual,
      IsSaddlePointOn (states n dual) (box ι dual) (payoff A B b) p z := by
    refine Sion.exists_isSaddlePointOn (states_nonempty dual) (states_convex dual)
      (states_compact dual) ?_ ?_ (box_convex dual) ⟨0, by simp [box]⟩ (box_compact dual) ?_ ?_
    · intro z _
      apply ContinuousOn.lowerSemicontinuousOn
      exact ((continuous_const.matrix_mul continuous_fst).matrix_trace.sub
        (continuous_snd.mul continuous_const)).continuousOn
    · intro z _
      refine ConvexOn.quasiconvexOn ⟨states_convex _, ?_⟩
      intro p _ q _ c d _ _ _
      apply le_of_eq
      simp only [payoff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, mul_add,
        Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul]
      ring
    · intro p _
      apply ContinuousOn.upperSemicontinuousOn
      exact ((((continuous_fst.smul continuous_const).add ((continuous_pencil A).comp
        continuous_snd)).matrix_mul continuous_const).matrix_trace.sub
        (continuous_const.mul (continuous_snd.dotProduct continuous_const))).continuousOn
    · intro p _
      refine ConcaveOn.quasiconcaveOn ⟨box_convex _, ?_⟩
      intro x _ y _ c d _ _ _
      apply le_of_eq
      simp only [payoff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, pencil_add,
        pencil_smul, add_dotProduct, smul_dotProduct, smul_eq_mul, add_smul, mul_smul,
        add_mul, Matrix.smul_mul, trace_add, trace_smul]
      ring
  obtain ⟨p, hp, z, hz, hs⟩ := ha
  refine ⟨p, hp, fun w hw => ?_⟩
  by_cases heq : z = 0
  · have h := hs p hp w hw
    simpa [heq, payoff, pencil] using h.trans (by simpa [heq, payoff, pencil] using he :
      payoff A B b p z ≤ ε)
  let c := ‖z‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr heq)
  have hn : ‖c • z‖ = 1 := by simpa [c] using norm_smul_inv_norm (𝕜 := ℝ) heq
  have hm : c • z ∈ box ι dual :=
    ⟨hn.le, mul_nonneg hc.le hz.2.1, fun h => by simp [hz.2.2 h]⟩
  have hu := hbound _ hm hn (c * payoff A B b p w) (fun q hq => by
    rw [payoff_smul]
    exact mul_le_mul_of_nonneg_left (hs q hq w hw) hc.le)
  rw [show c = ‖z‖⁻¹ from rfl, ← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr heq)] at hu
  exact hu.trans (mul_le_of_le_one_right he hz.1)

private theorem leastEig_of_states {M : Matrix n n ℝ} (hM : M.IsHermitian) {r : ℝ}
    (h : ∀ Y : Matrix n n ℝ, Y.PosSemidef → Y.trace = 1 → r ≤ (M * Y).trace) :
    r ≤ leastEig hM := by
  rw [← shift_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.sub (isHermitian_one.smul (star_trivial _)), fun v => ?_⟩
  by_cases heq : v = 0
  · simp [heq]
  let d := v ⬝ᵥ star v
  have hd : 0 < d := dotProduct_self_star_pos_iff.mpr heq
  have ht := h _ ((posSemidef_vecMulVec_self_star v).smul (inv_pos.mpr hd).le)
    (by rw [trace_smul, trace_vecMulVec, smul_eq_mul]; exact inv_mul_cancel₀ hd.ne')
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hd,
    mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at ht
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg, dotProduct_comm (star v) v]
  exact ht

variable (hA : ∀ i, (A i).IsHermitian) (hB : B.IsHermitian)

/-- Dual minimax witness valid against every point of the half box. -/
theorem dual_minimax (he : 0 ≤ ε) (h : fD hA hB ≤ ε) :
    ∃ Y : Matrix n n ℝ, Y.PosSemidef ∧ Y.trace = 1 ∧
      ∀ z : ℝ × (ι → ℝ), ‖z‖ ≤ 1 → 0 ≤ z.1 →
        z.1 * (B * Y).trace + z.2 ⬝ᵥ constraints A Y ≤ ε := by
  have hm := minimax (A := A) (B := B) (b := 0) True he
  have hbound : ∀ (z : ℝ × (ι → ℝ)), z ∈ box ι True → ‖z‖ = 1 → ∀ r : ℝ,
      (∀ p ∈ states n True, r ≤ payoff A B 0 p z) → r ≤ ε := by
    intro z hz hn r hr
    apply le_trans _ ((dual_le hA hB z hn hz.2.1).trans h)
    apply leastEig_of_states
    intro Y hY ht
    simpa [payoff] using hr (Y, 0) ⟨hY, le_rfl, by simp [ht], fun _ => rfl⟩
  obtain ⟨⟨Y, u⟩, ⟨hY, _, ht, hu⟩, hmax⟩ := hm hbound
  refine ⟨Y, hY, by simpa [show u = 0 from hu trivial] using ht, ?_⟩
  intro z hz ht
  simpa [payoff, add_mul, Matrix.smul_mul, trace_pencil] using hmax z ⟨hz, ht, by simp⟩

variable [Nonempty ι]

/-- Primal minimax witness valid against every point of the box. -/
theorem primal_minimax (he : 0 ≤ ε) (h : fP hA b ≤ ε) :
    ∃ (Y : Matrix n n ℝ) (u : ℝ), Y.PosSemidef ∧ 0 ≤ u ∧ Y.trace + u = 1 ∧
      ∀ x : ι → ℝ, ‖x‖ ≤ 1 → x ⬝ᵥ constraints A Y - u * (x ⬝ᵥ b) ≤ ε := by
  have hm := minimax (A := A) (B := 0) (b := b) False he
  have hbound : ∀ (z : ℝ × (ι → ℝ)), z ∈ box ι False → ‖z‖ = 1 → ∀ r : ℝ,
      (∀ p ∈ states n False, r ≤ payoff A 0 b p z) → r ≤ ε := by
    rintro ⟨t,x⟩ hz hn r hr
    have ht : t = 0 := hz.2.2 id
    have hx : ‖x‖ = 1 := by simpa [ht, Prod.norm_def] using hn
    apply le_trans _ ((primal_le hA b x hx).trans h)
    refine le_min (leastEig_of_states _ ?_) ?_
    · intro Y hY hy
      simpa [payoff] using hr (Y, 0) ⟨hY, le_rfl, by simp [hy], by simp⟩
    · simpa [payoff] using hr (0, 1) ⟨.zero, zero_le_one, by simp, by simp⟩
  obtain ⟨⟨Y, u⟩, ⟨hY, hu, ht, _⟩, hmax⟩ := hm hbound
  refine ⟨Y, u, hY, hu, ht, ?_⟩
  intro x hx
  simpa [payoff, trace_pencil] using hmax (0, x)
    ⟨by simpa [Prod.norm_def] using hx, le_rfl, fun _ => rfl⟩

/-- Contact data before dividing by the maximum diagonal of Y. -/
structure PrimalContact (A : ι → Matrix n n ℝ) (b : ι → ℝ) (ε : ℝ) where
  x : ι → ℝ
  Y : Matrix n n ℝ
  u : ℝ
  norm_x : ‖x‖ = 1
  psd_Y : Y.PosSemidef
  psd_Z : (pencil A x + ε • (1 : Matrix n n ℝ)).PosSemidef
  u_nonneg : 0 ≤ u
  tr : Y.trace + u = 1
  bx : x ⬝ᵥ b ≤ ε
  test : ∀ y : ι → ℝ, ‖y‖ ≤ 1 → y ⬝ᵥ constraints A Y - u * (y ⬝ᵥ b) ≤ ε

/-- Dual contact data before dividing by ‖x‖ and the maximum diagonal of Y. -/
structure DualContact (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (ε : ℝ) where
  z : ℝ × (ι → ℝ)
  Y : Matrix n n ℝ
  norm_z : ‖z‖ = 1
  t_nonneg : 0 ≤ z.1
  psd_Y : Y.PosSemidef
  psd_Z : (z.1 • B + pencil A z.2 + ε • (1 : Matrix n n ℝ)).PosSemidef
  tr : Y.trace = 1
  test : ∀ w : ℝ × (ι → ℝ), ‖w‖ ≤ 1 → 0 ≤ w.1 →
      w.1 * (B * Y).trace + w.2 ⬝ᵥ constraints A Y ≤ ε

theorem primal_contact (h : |fP hA b| ≤ ε) : Nonempty (PrimalContact A b ε) := by
  obtain ⟨Y, u, hy, hu, ht, he⟩ :=
    primal_minimax hA ((abs_nonneg _).trans h) ((le_abs_self _).trans h)
  obtain ⟨x, hn, hx⟩ := (primal_attained hA b).1
  have hl := (abs_le.mp h).1
  rw [← hx, primalObj, le_min_iff, ← shift_iff, neg_smul, sub_neg_eq_add, neg_le_neg_iff] at hl
  exact ⟨⟨x, Y, u, hn, hy, hl.1, hu, ht, hl.2, he⟩⟩

omit [Nonempty ι] in
theorem dual_contact (h : |fD hA hB| ≤ ε) : Nonempty (DualContact A B ε) := by
  obtain ⟨Y, hy, ht, he⟩ :=
    dual_minimax hA hB ((abs_nonneg _).trans h) ((le_abs_self _).trans h)
  obtain ⟨z, ⟨hn, hz⟩, hx⟩ := (dual_attained hA hB).1
  have hl := (abs_le.mp h).1
  rw [← hx, dualObj, ← shift_iff, neg_smul, sub_neg_eq_add] at hl
  exact ⟨⟨z, Y, hn, hz, hy, hl, ht, he⟩⟩

variable {A' : ι → Matrix n n ℝ}

def PrimalContact.Z (p : PrimalContact A b ε) := pencil A p.x + ε • (1 : Matrix n n ℝ)
def DualContact.Z (p : DualContact A B ε) :=
  p.z.1 • B + pencil A p.z.2 + ε • (1 : Matrix n n ℝ)

omit [Nonempty n] [Nonempty ι] in
theorem PrimalContact.cross_trace (p : PrimalContact A b ε) (q : PrimalContact A' b ε) :
    q.x ⬝ᵥ (constraints A p.Y - constraints A' p.Y) + (q.Z * p.Y).trace ≤ 2 * ε := by
  have h := p.test q.x q.norm_x.le
  rw [PrimalContact.Z, add_mul, trace_add, trace_pencil, Matrix.smul_mul, one_mul, trace_smul,
    smul_eq_mul, dotProduct_sub]
  linarith [mul_le_mul_of_nonneg_left q.bx p.u_nonneg, congrArg (ε * ·) p.tr]

omit [Nonempty n] [Nonempty ι] in
theorem DualContact.cross_trace (p : DualContact A B ε) (q : DualContact A' B ε) :
    q.z.2 ⬝ᵥ (constraints A p.Y - constraints A' p.Y) + (q.Z * p.Y).trace ≤ 2 * ε := by
  have h := p.test q.z q.norm_z.le q.t_nonneg
  simp only [DualContact.Z, add_mul, trace_add, trace_pencil, Matrix.smul_mul, one_mul,
    trace_smul, smul_eq_mul, dotProduct_sub, p.tr]
  linarith

omit [Nonempty n] [Nonempty ι] in
theorem PrimalContact.cross (p : PrimalContact A b ε) (q : PrimalContact A' b ε) :
    q.x ⬝ᵥ (constraints A p.Y - constraints A' p.Y) ≤ 2 * ε :=
  (le_add_of_nonneg_right (trace_product_nonneg q.psd_Z p.psd_Y)).trans (p.cross_trace q)

omit [Nonempty n] [Nonempty ι] in
theorem DualContact.cross (p : DualContact A B ε) (q : DualContact A' B ε) :
    q.z.2 ⬝ᵥ (constraints A p.Y - constraints A' p.Y) ≤ 2 * ε :=
  (le_add_of_nonneg_right (trace_product_nonneg q.psd_Z p.psd_Y)).trans (p.cross_trace q)

omit [Nonempty n] [Nonempty ι] in
theorem PrimalContact.complementarity (p : PrimalContact A b ε) :
    (p.Z * p.Y).trace ≤ 2 * ε := by simpa using p.cross_trace p

omit [Nonempty n] [Nonempty ι] in
theorem DualContact.complementarity (p : DualContact A B ε) :
    (p.Z * p.Y).trace ≤ 2 * ε := by simpa using p.cross_trace p

omit [Nonempty ι] in
private theorem l1_test (x : ι → ℝ) : ∃ y : ι → ℝ, ‖y‖ ≤ 1 ∧ y ⬝ᵥ x = ∑ i, |x i| := by
  refine ⟨fun i => if 0 ≤ x i then 1 else -1, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    split <;> simp
  · unfold dotProduct
    exact Finset.sum_congr rfl fun i _ => by
      dsimp
      split
      · rename_i h; simp [abs_of_nonneg h]
      · rename_i h; simp [abs_of_neg (not_le.mp h)]

omit [Nonempty n] [Nonempty ι] in
theorem PrimalContact.residual (p : PrimalContact A b ε) :
    ∑ i, |(constraints A p.Y - p.u • b) i| ≤ ε := by
  obtain ⟨y, hy, he⟩ := l1_test (constraints A p.Y - p.u • b)
  rw [← he, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  exact p.test y hy

omit [Nonempty n] [Nonempty ι] in
theorem DualContact.residual (p : DualContact A B ε) :
    max (B * p.Y).trace 0 + ∑ i, |constraints A p.Y i| ≤ ε := by
  obtain ⟨y, hy, he⟩ := l1_test (constraints A p.Y)
  rcases le_total (B * p.Y).trace 0 with h | h
  · have ht := p.test (0,y) (by simpa [Prod.norm_def] using hy) le_rfl
    simpa [he, max_eq_right h] using ht
  · have ht := p.test (1,y) (by simpa [Prod.norm_def] using hy) zero_le_one
    simpa [he, max_eq_left h] using ht

/-- Largest eigenvalue, the spectral norm on PSD matrices. -/
def topEig {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :=
  Finset.univ.sup' Finset.univ_nonempty hY.isHermitian.eigenvalues

theorem topEig_nonneg {Y : Matrix n n ℝ} (hY : Y.PosSemidef) : 0 ≤ topEig hY := by
  let i := Classical.arbitrary n
  exact (hY.eigenvalues_nonneg i).trans (Finset.le_sup' _ (Finset.mem_univ i))

open Unitary in
theorem psd_square_bound {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    (topEig hY • Y - Y * Y).PosSemidef := by
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hY.isHermitian.eigenvectorUnitary
  let d := hY.isHermitian.eigenvalues
  have h : Y = F (diagonal d) := by simpa [F, d] using hY.isHermitian.spectral_theorem
  have he : topEig hY • Y - Y * Y =
      F (topEig hY • diagonal d - diagonal d * diagonal d) := by
    rw [map_sub, map_smul, map_mul, ← h]
  rw [he, ← diagonal_smul, diagonal_mul_diagonal, diagonal_sub]
  simp only [F, conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
    posSemidef_diagonal_iff, Pi.smul_apply, smul_eq_mul, sub_nonneg]
  intro i
  exact mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ i))
    (hY.eigenvalues_nonneg i)

/-- Squared Frobenius norm bound from the complementarity proof. -/
theorem product_sq {Z Y : Matrix n n ℝ} (hZ : Z.PosSemidef) (hY : Y.PosSemidef) :
    (∑ i, ∑ j, (Z * Y) i j ^ 2) ≤ topEig hZ * topEig hY * (Z * Y).trace := by
  have hy2 : (Y * Y).PosSemidef := by
    simpa only [hY.isHermitian.eq] using posSemidef_self_mul_conjTranspose Y
  have h₁ := trace_product_nonneg (psd_square_bound hZ) hy2
  have h₂ := trace_product_nonneg hZ (psd_square_bound hY)
  rw [sub_mul, trace_sub, Matrix.smul_mul, trace_smul, smul_eq_mul, sub_nonneg] at h₁
  rw [mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul, sub_nonneg] at h₂
  calc
    _ = (Z * Y * (Z * Y)ᴴ).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        conjTranspose_apply, star_trivial, sq]
    _ = (Z * Z * (Y * Y)).trace := by
      rw [conjTranspose_mul, hZ.isHermitian.eq, hY.isHermitian.eq, ← Matrix.mul_assoc,
        trace_mul_cycle, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ ≤ topEig hZ * (Z * (Y * Y)).trace := h₁
    _ ≤ topEig hZ * (topEig hY * (Z * Y).trace) :=
      mul_le_mul_of_nonneg_left h₂ (topEig_nonneg hZ)
    _ = _ := (mul_assoc _ _ _).symm

/-! Lower bounds for the scaling denominators. No encoding convention is assumed. -/

/-- The spectral norm of a real symmetric matrix. -/
def opBound {M : Matrix n n ℝ} (hM : M.IsHermitian) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => |hM.eigenvalues i|

open Unitary in
theorem trace_abs_le {M Y : Matrix n n ℝ} (hM : M.IsHermitian) (hY : Y.PosSemidef) :
    |(M * Y).trace| ≤ opBound hM * Y.trace := by
  have hb (i) : |hM.eigenvalues i| ≤ opBound hM :=
    Finset.le_sup' (fun j => |hM.eigenvalues j|) (Finset.mem_univ i)
  let c := opBound hM
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) hM.eigenvectorUnitary
  let d := hM.eigenvalues
  have h : M = F (diagonal d) := by simpa [F, d] using hM.spectral_theorem
  have h₁ : (c • (1 : Matrix n n ℝ) + M).PosSemidef := by
    have he : c • (1 : Matrix n n ℝ) + M = F (c • 1 + diagonal d) := by
      rw [map_add, map_smul, map_one, ← h]
    rw [he, ← diagonal_one, ← diagonal_smul, diagonal_add]
    simp only [F, conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
      posSemidef_diagonal_iff, Pi.smul_apply, smul_eq_mul, mul_one]
    intro i
    exact neg_le_iff_add_nonneg'.mp (abs_le.mp (hb i)).1
  have h₂ : (c • (1 : Matrix n n ℝ) - M).PosSemidef := by
    have he : c • (1 : Matrix n n ℝ) - M = F (c • 1 - diagonal d) := by
      rw [map_sub, map_smul, map_one, ← h]
    rw [he, ← diagonal_one, ← diagonal_smul, diagonal_sub]
    simp only [F, conjStarAlgAut_apply, isUnit_coe.posSemidef_star_right_conjugate_iff,
      posSemidef_diagonal_iff, Pi.smul_apply, smul_eq_mul, mul_one]
    intro i
    exact sub_nonneg.mpr (abs_le.mp (hb i)).2
  have h₃ := trace_product_nonneg h₁ hY
  have h₄ := trace_product_nonneg h₂ hY
  simp only [add_mul, sub_mul, Matrix.smul_mul, one_mul, trace_add, trace_sub,
    trace_smul, smul_eq_mul, c] at h₃ h₄
  rw [abs_le]
  constructor <;> linarith

def maxDiag (Y : Matrix n n ℝ) := Finset.univ.sup' Finset.univ_nonempty fun i => Y i i

omit [DecidableEq n] in
theorem trace_le_dim (Y : Matrix n n ℝ) :
    Y.trace ≤ Fintype.card n * maxDiag Y := by
  have h : Y.trace ≤ ∑ _ : n, maxDiag Y :=
    Finset.sum_le_sum fun i _ => Finset.le_sup' _ (Finset.mem_univ i)
  simpa using h

omit [Nonempty ι] in
theorem PrimalContact.denominator (p : PrimalContact A b ε) (i : ι) :
    |b i| - ε ≤ (|b i| + opBound (hA i)) * (Fintype.card n * maxDiag p.Y) := by
  have hb : |constraints A p.Y i - p.u * b i| ≤ ε :=
    (Finset.single_le_sum (f := fun j => |(constraints A p.Y - p.u • b) j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans p.residual
  have ha : |constraints A p.Y i| ≤ opBound (hA i) * p.Y.trace :=
    trace_abs_le (hA i) p.psd_Y
  have hlu : p.u * |b i| ≤ opBound (hA i) * p.Y.trace + ε := by
    have h := abs_sub_le (p.u * b i) (constraints A p.Y i) 0
    rw [sub_zero, sub_zero, abs_sub_comm (p.u * b i), abs_mul, abs_of_nonneg p.u_nonneg] at h
    linarith
  have hn : 0 ≤ opBound (hA i) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j => |(hA i).eigenvalues j|)
      (Finset.mem_univ (Classical.arbitrary n)))
  apply le_trans _ (mul_le_mul_of_nonneg_left (trace_le_dim p.Y) (add_nonneg (abs_nonneg _) hn))
  linarith [congrArg (|b i| * ·) p.tr]

omit [Nonempty ι] in
theorem DualContact.denominator (p : DualContact A B ε) :
    ‖p.z.2‖ = 1 ∨
      -leastEig hB - ε ≤ ‖p.z.2‖ * ∑ i, opBound (hA i) := by
  have hz := p.norm_z
  rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg p.t_nonneg] at hz
  rcases le_total p.z.1 ‖p.z.2‖ with h | h
  · left; rwa [max_eq_right h] at hz
  right
  rw [max_eq_left h] at hz
  have hmin : -(‖p.z.2‖ * ∑ i, opBound (hA i)) - ε ≤ leastEig hB := by
    apply leastEig_of_states
    intro Y hY ht
    have htr := trace_product_nonneg p.psd_Z hY
    simp only [hz, one_smul, add_mul, trace_add, Matrix.smul_mul, trace_smul, smul_eq_mul,
      ht, one_mul, mul_one, trace_pencil] at htr
    have hb : p.z.2 ⬝ᵥ constraints A Y ≤ ‖p.z.2‖ * ∑ i, opBound (hA i) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply (le_abs_self _).trans
      rw [abs_mul]
      have ha : |constraints A Y i| ≤ opBound (hA i) := by
        simpa [constraints, ht] using trace_abs_le (hA i) hY
      exact mul_le_mul (by simpa using norm_le_pi_norm p.z.2 i) ha (abs_nonneg _) (norm_nonneg _)
    linarith
  linarith

omit [Nonempty ι] in
include hA in
theorem PrimalContact.diag_pos (p : PrimalContact A b ε) (i : ι) (hb : ε < |b i|) :
    0 < maxDiag p.Y := by
  have h := (sub_pos.mpr hb).trans_le (PrimalContact.denominator hA p i)
  have hn : 0 ≤ opBound (hA i) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun j => |(hA i).eigenvalues j|)
      (Finset.mem_univ (Classical.arbitrary n)))
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (by positivity)) (by positivity)

omit [Nonempty ι] in
theorem DualContact.diag_pos (p : DualContact A B ε) : 0 < maxDiag p.Y := by
  have h := trace_le_dim p.Y
  rw [p.tr] at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)

omit [Nonempty ι] in
include hA in
theorem DualContact.norm_pos (p : DualContact A B ε) (hb : ε < -leastEig hB) :
    0 < ‖p.z.2‖ := by
  rcases DualContact.denominator hA hB p with h | h
  · rw [h]; exact zero_lt_one
  by_contra! he
  rw [le_antisymm he (norm_nonneg _), zero_mul] at h
  linarith

/-- The normalized relations. The two reciprocal scales are left explicit
so the encoding and precision estimates can be checked independently. -/
structure Normalized (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (b : ι → ℝ)
    (ε α β : ℝ) (x : ι → ℝ) (t u : ℝ) (Y Z : Matrix n n ℝ) : Prop where
  norm_x : ‖x‖ = 1
  diag : maxDiag Y = 1
  t_bound : 0 ≤ t ∧ t ≤ α
  u_bound : 0 ≤ u ∧ u ≤ β
  psd_Y : Y.PosSemidef
  psd_Z : Z.PosSemidef
  shift : Z - t • B - pencil A x = (α * ε) • (1 : Matrix n n ℝ)
  residual : ∑ i, |(constraints A Y - u • b) i| ≤ β * ε
  tr : (Z * Y).trace ≤ α * β * (2 * ε)

omit [Nonempty ι] in
theorem Normalized.product {α β t u : ℝ} {x : ι → ℝ} {Y Z : Matrix n n ℝ}
    (p : Normalized A B b ε α β x t u Y Z) :
    (∑ i, ∑ j, (Z * Y) i j ^ 2) ≤ topEig p.psd_Z * topEig p.psd_Y * (α * β * (2 * ε)) :=
  (product_sq p.psd_Z p.psd_Y).trans
    (mul_le_mul_of_nonneg_left p.tr (mul_nonneg (topEig_nonneg _) (topEig_nonneg _)))

omit [Nonempty ι] in
private theorem normalize {x : ι → ℝ} {t u : ℝ} {Y Z : Matrix n n ℝ}
    (hx : 0 < ‖x‖) (hd : 0 < maxDiag Y) (ht : 0 ≤ t ∧ t ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hY : Y.PosSemidef) (hZ : Z.PosSemidef)
    (hshift : Z = t • B + pencil A x + ε • (1 : Matrix n n ℝ))
    (hres : ∑ i, |(constraints A Y - u • b) i| ≤ ε) (htr : (Z * Y).trace ≤ 2 * ε) :
    Normalized A B b ε ‖x‖⁻¹ (maxDiag Y)⁻¹ (‖x‖⁻¹ • x)
      (‖x‖⁻¹ * t) ((maxDiag Y)⁻¹ * u) ((maxDiag Y)⁻¹ • Y) (‖x‖⁻¹ • Z) := by
  have ha := (inv_pos.mpr hx).le
  have hb := (inv_pos.mpr hd).le
  refine ⟨?_, ?_, ⟨mul_nonneg ha ht.1, mul_le_of_le_one_right ha ht.2⟩,
    ⟨mul_nonneg hb hu.1, mul_le_of_le_one_right hb hu.2⟩, hY.smul hb, hZ.smul ha,
    ?_, ?_, ?_⟩
  · simpa using norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx)
  · apply le_antisymm
    · apply (Finset.sup'_le_iff _ _).mpr
      intro i _
      change (maxDiag Y)⁻¹ * Y i i ≤ 1
      rw [← div_eq_inv_mul, div_le_iff₀ hd, one_mul]
      exact Finset.le_sup' (fun j => Y j j) (Finset.mem_univ i)
    · obtain ⟨i, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => Y j j)
      apply le_trans _ (Finset.le_sup' (fun j => ((maxDiag Y)⁻¹ • Y) j j) (Finset.mem_univ i))
      change 1 ≤ (maxDiag Y)⁻¹ * Y i i
      rw [← show maxDiag Y = Y i i from he, inv_mul_cancel₀ hd.ne']
  · rw [pencil_smul, hshift]
    module
  · have he : constraints A ((maxDiag Y)⁻¹ • Y) = (maxDiag Y)⁻¹ • constraints A Y := by
      ext i
      simp [constraints]
    rw [he, mul_smul, ← smul_sub]
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hb, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hres hb
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left htr (mul_nonneg ha hb)

omit [Nonempty ι] in
include hA in
theorem PrimalContact.normalized (p : PrimalContact A b ε) (B : Matrix n n ℝ)
    (i : ι) (hb : ε < |b i|) :
    Normalized A B b ε 1 (maxDiag p.Y)⁻¹ p.x 0
      ((maxDiag p.Y)⁻¹ * p.u) ((maxDiag p.Y)⁻¹ • p.Y) p.Z := by
  have ht : 0 < ‖p.x‖ := by rw [p.norm_x]; exact zero_lt_one
  have hu : p.u ≤ 1 := by linarith [p.tr, p.psd_Y.trace_nonneg]
  have h := normalize (B := B) ht (PrimalContact.diag_pos hA p i hb)
    ⟨le_refl 0, zero_le_one⟩ ⟨p.u_nonneg, hu⟩ p.psd_Y p.psd_Z
    (by simp) p.residual p.complementarity
  simpa [p.norm_x, PrimalContact.Z] using h

omit [Nonempty ι] in
include hA in
theorem DualContact.normalized (p : DualContact A B ε) (b : ι → ℝ) (hb : ε < -leastEig hB) :
    Normalized A B b ε ‖p.z.2‖⁻¹ (maxDiag p.Y)⁻¹ (‖p.z.2‖⁻¹ • p.z.2)
      (‖p.z.2‖⁻¹ * p.z.1) 0 ((maxDiag p.Y)⁻¹ • p.Y) (‖p.z.2‖⁻¹ • p.Z) := by
  have ht : p.z.1 ≤ 1 := by
    have h := p.norm_z
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg p.t_nonneg] at h
    exact (le_max_left _ _).trans h.le
  have hr : ∑ i, |(constraints A p.Y - (0 : ℝ) • b) i| ≤ ε := by
    simp only [zero_smul, sub_zero]
    exact (le_add_of_nonneg_left (le_max_right _ _)).trans p.residual
  have h := normalize (DualContact.norm_pos hA hB p hb) p.diag_pos
    ⟨p.t_nonneg, ht⟩ ⟨le_refl 0, zero_le_one⟩ p.psd_Y p.psd_Z
    rfl hr p.complementarity
  simpa [DualContact.Z] using h

omit [Nonempty n] [Nonempty ι] [DecidableEq n] in
theorem scale_cross {x : ι → ℝ} {Y : Matrix n n ℝ} {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β)
    (h : x ⬝ᵥ (constraints A Y - constraints A' Y) ≤ 2 * ε) :
    (α • x) ⬝ᵥ (constraints A (β • Y) - constraints A' (β • Y)) ≤ α * β * (2 * ε) := by
  have he (C : ι → Matrix n n ℝ) : constraints C (β • Y) = β • constraints C Y := by
    ext i
    simp [constraints, Matrix.mul_smul]
  rw [he, he, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left h (mul_nonneg ha hb)

omit [Nonempty ι] in
include hA in
theorem PrimalContact.normalized_cross (p : PrimalContact A b ε) (q : PrimalContact A' b ε)
    (i : ι) (hb : ε < |b i|) :
    q.x ⬝ᵥ (constraints A ((maxDiag p.Y)⁻¹ • p.Y) -
      constraints A' ((maxDiag p.Y)⁻¹ • p.Y)) ≤ (maxDiag p.Y)⁻¹ * (2 * ε) := by
  simpa using scale_cross (α := 1) zero_le_one
    (inv_nonneg.mpr (PrimalContact.diag_pos hA p i hb).le) (p.cross q)

omit [Nonempty ι] in
theorem DualContact.normalized_cross (p : DualContact A B ε) (q : DualContact A' B ε) :
    (‖q.z.2‖⁻¹ • q.z.2) ⬝ᵥ (constraints A ((maxDiag p.Y)⁻¹ • p.Y) -
      constraints A' ((maxDiag p.Y)⁻¹ • p.Y)) ≤ ‖q.z.2‖⁻¹ * (maxDiag p.Y)⁻¹ * (2 * ε) :=
  scale_cross (inv_nonneg.mpr (norm_nonneg _)) (inv_nonneg.mpr p.diag_pos.le) (p.cross q)


/-! Final precision comparison with r = R^T and ε = 1/r^100.
The hypotheses state the input-dependent size estimates explicitly. -/

private theorem tiny {r : ℝ} (hr : 2 ≤ r) (he : ε ≤ (r ^ 100)⁻¹) :
    2 * r ^ 4 * ε ≤ ((r ^ 20)⁻¹ / 3) ^ 2 := by
  have hp : 0 < r := by linarith
  have h : 18 ≤ r ^ 56 := by
    calc
      _ ≤ (2 : ℝ) ^ 56 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ 2 * r ^ 4 * (r ^ 100)⁻¹ := by gcongr
    _ ≤ _ := by field_simp; linarith

theorem cross_precision {r α β : ℝ} (hr : 2 ≤ r) (he : ε ≤ (r ^ 100)⁻¹)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (ha' : α ≤ r) (hb' : β ≤ r) :
    α * β * (2 * ε) ≤ (r ^ 10)⁻¹ := by
  have hp : 0 < r := by linarith
  have h : 2 ≤ r ^ 88 :=
    le_trans (show (2 : ℝ) ≤ 2 ^ 88 by norm_num) (pow_le_pow_left₀ (by norm_num) hr _)
  calc
    _ ≤ α * β * (2 * (r ^ 100)⁻¹) := by gcongr
    _ ≤ r * r * (2 * (r ^ 100)⁻¹) := by gcongr
    _ ≤ _ := by field_simp; linarith

omit [Nonempty ι] in
theorem Normalized.precision {α β t u r : ℝ} {x : ι → ℝ} {Y Z : Matrix n n ℝ}
    (p : Normalized A B b ε α β x t u Y Z)
    (hr : 2 ≤ r) (he : ε ≤ (r ^ 100)⁻¹) (he' : 0 ≤ ε)
    (hn : (Fintype.card n : ℝ) ≤ r) (ha : α ≤ r) (hb : β ≤ r)
    (hz : topEig p.psd_Z ≤ r) (hy : topEig p.psd_Y ≤ r) :
    Real.sqrt (∑ i, ∑ j, (Z - t • B - pencil A x) i j ^ 2) +
      Real.sqrt (∑ i, ((constraints A Y - u • b) i) ^ 2) +
      Real.sqrt (∑ i, ∑ j, (Z * Y) i j ^ 2) ≤ (r ^ 20)⁻¹ := by
  have h1 : 1 ≤ r := by linarith
  have hr' : 0 < r := by linarith
  have ha' := p.t_bound.1.trans p.t_bound.2
  have hb' := p.u_bound.1.trans p.u_bound.2
  have he1 : ε ≤ 1 := he.trans (inv_le_one_of_one_le₀ (one_le_pow₀ h1))
  have hsq : ε ^ 2 ≤ ε := by nlinarith
  have hs (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ r) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ r) :
      d * (c * ε) ^ 2 ≤ ((r ^ 20)⁻¹ / 3) ^ 2 := by
    rw [mul_pow, ← mul_assoc]
    apply le_trans _ (tiny hr he)
    apply mul_le_mul _ hsq (sq_nonneg _) (by positivity)
    calc
      _ ≤ r * r ^ 2 := by gcongr
      _ = r ^ 3 := by ring
      _ ≤ r ^ 4 := pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := by linarith [pow_nonneg hr'.le 4]
  have h₁ : Real.sqrt (∑ i, ∑ j, (Z - t • B - pencil A x) i j ^ 2) ≤ (r ^ 20)⁻¹ / 3 := by
    rw [Real.sqrt_le_iff, p.shift]
    refine ⟨by positivity, ?_⟩
    simpa [Matrix.one_apply, mul_ite, ite_pow, zero_pow] using hs α ha' ha _ (by positivity) hn
  have h₂ : Real.sqrt (∑ i, ((constraints A Y - u • b) i) ^ 2) ≤ (r ^ 20)⁻¹ / 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (fun i _ => abs_nonneg ((constraints A Y - u • b) i))
    simp only [sq_abs] at h
    apply h.trans
    apply le_trans _ (by simpa using hs β hb' hb 1 zero_le_one h1 :
      (β * ε) ^ 2 ≤ ((r ^ 20)⁻¹ / 3) ^ 2)
    exact pow_le_pow_left₀ (by positivity) p.residual _
  have h₃ : Real.sqrt (∑ i, ∑ j, (Z * Y) i j ^ 2) ≤ (r ^ 20)⁻¹ / 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, p.product.trans (le_trans ?_ (tiny hr he))⟩
    have hY := topEig_nonneg p.psd_Y
    have hZ := topEig_nonneg p.psd_Z
    calc
      _ ≤ r * r * (r * r * (2 * ε)) := by gcongr
      _ = _ := by ring
  linarith only [h₁, h₂, h₃]

/-! Upper bounds for all the size hypotheses in Normalized.precision.
Only the dimensions, input eigenvalues, ε and the chosen scalar caps occur
on the right-hand sides. -/

omit [Nonempty ι] in
theorem PrimalContact.scale_le (p : PrimalContact A b ε) (i : ι) (hb : ε < |b i|)
    {s : ℝ} (hs : (Fintype.card n : ℝ) * (|b i| + opBound (hA i)) ≤ s * (|b i| - ε)) :
    (maxDiag p.Y)⁻¹ ≤ s := by
  have hd := PrimalContact.diag_pos hA p i hb
  rw [inv_le_iff_one_le_mul₀ hd]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
  linarith only [PrimalContact.denominator hA p i, mul_le_mul_of_nonneg_right hs hd.le]

omit [Nonempty ι] in
theorem DualContact.yScale_le (p : DualContact A B ε) :
    (maxDiag p.Y)⁻¹ ≤ (Fintype.card n : ℝ) := by
  rw [inv_le_iff_one_le_mul₀ p.diag_pos, ← p.tr]
  exact trace_le_dim p.Y

omit [Nonempty ι] in
theorem DualContact.xScale_le (p : DualContact A B ε) (hb : ε < -leastEig hB)
    {s : ℝ} (hs : 1 ≤ s) (hs' : (∑ i, opBound (hA i)) ≤ s * (-leastEig hB - ε)) :
    ‖p.z.2‖⁻¹ ≤ s := by
  rcases DualContact.denominator hA hB p with h | h
  · simpa [h] using hs
  have hx := DualContact.norm_pos hA hB p hb
  rw [inv_le_iff_one_le_mul₀ hx]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
  linarith only [h, mul_le_mul_of_nonneg_left hs' hx.le]

theorem topEig_le_trace {Y : Matrix n n ℝ} (hY : Y.PosSemidef) :
    topEig hY ≤ Y.trace := by
  have h : Y.trace = ∑ i, hY.isHermitian.eigenvalues i := by
    simpa using hY.isHermitian.trace_eq_sum_eigenvalues
  rw [h]
  apply (Finset.sup'_le_iff _ _).mpr
  intro i hi
  exact Finset.single_le_sum (fun i _ => hY.eigenvalues_nonneg i) hi

omit [Nonempty ι] in
theorem Normalized.y_bound {α β t u : ℝ} {x : ι → ℝ} {Y Z : Matrix n n ℝ}
    (p : Normalized A B b ε α β x t u Y Z) : topEig p.psd_Y ≤ (Fintype.card n : ℝ) := by
  simpa [p.diag] using (topEig_le_trace p.psd_Y).trans (trace_le_dim Y)

theorem trace_bound {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    |M.trace| ≤ opBound hM * Fintype.card n := by
  simpa using trace_abs_le hM (PosSemidef.one (n := n) (R := ℝ))

omit [Nonempty ι] in
theorem Normalized.z_bound {α β t u : ℝ} {x : ι → ℝ} {Y Z : Matrix n n ℝ}
    (p : Normalized A B b ε α β x t u Y Z) :
    topEig p.psd_Z ≤ (t * opBound hB + (∑ i, opBound (hA i)) + α * ε) * Fintype.card n := by
  have hp : (pencil A x).trace ≤ (∑ i, opBound (hA i)) * Fintype.card n := by
    rw [pencil, trace_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [trace_smul, smul_eq_mul]
    have hx : |x i| ≤ 1 := by simpa [p.norm_x] using norm_le_pi_norm x i
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (trace_bound (hA i))
  have hb := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (trace_bound hB)) p.t_bound.1
  have hz : Z = (α * ε) • (1 : Matrix n n ℝ) + pencil A x + t • B := by
    rw [← p.shift]
    abel
  apply (topEig_le_trace p.psd_Z).trans
  rw [hz, trace_add, trace_add, trace_smul, trace_smul, trace_one, smul_eq_mul, smul_eq_mul]
  linarith only [hp, hb]

end
end SmoothedSDP.Contact
