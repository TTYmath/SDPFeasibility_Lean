import SmoothedSDP.Contact
import SmoothedSDP.Eigenvalue

/-!
# Simultaneous contact witnesses

Use the set of exceptional inputs as Ω. The applications take s = R^(1/100)
and r = R^T. Hypotheses below involve only the input matrices, b and the
precision parameters. They do not require any information about maximizers.
-/
noncomputable section
namespace SmoothedSDP.Contact
open Matrix Sign
variable {Ω ι n : Type*} [Fintype ι] [Fintype n] [Nonempty n] [DecidableEq n]
variable {A : Ω → ι → Matrix n n ℝ} {B : Matrix n n ℝ} {b : ι → ℝ}
variable {ε r s : ℝ}

/-- Equation (9), stated with explicit Frobenius and Euclidean norms. -/
structure Witness (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) (b : ι → ℝ) (s r : ℝ) where
  x : ι → ℝ
  t : ℝ
  u : ℝ
  Y : Matrix n n ℝ
  Z : Matrix n n ℝ
  norm_x : ‖x‖ = 1
  t_range : 0 ≤ t ∧ t ≤ s
  u_range : 0 ≤ u ∧ u ≤ s
  psd_Y : Y.PosSemidef
  psd_Z : Z.PosSemidef
  diag : maxDiag Y = 1
  err : Real.sqrt (∑ i, ∑ j, (Z - t • B - pencil A x) i j ^ 2) +
      Real.sqrt (∑ i, ((constraints A Y - u • b) i) ^ 2) +
      Real.sqrt (∑ i, ∑ j, (Z * Y) i j ^ 2) ≤ (r ^ 20)⁻¹

/-- Equation (10), for every ordered pair in a single choice of witnesses. -/
def Cross (w : ∀ U, Witness (A U) B b s r) :=
  ∀ U V, (w V).x ⬝ᵥ (constraints (A U) (w U).Y - constraints (A V) (w U).Y)
    ≤ (r ^ 10)⁻¹

/-- Explicit sufficient input and precision bounds for the norm estimates. -/
structure SizeBounds (hA : ∀ U i, (A U i).IsHermitian) (hB : B.IsHermitian) (ε s r : ℝ) : Prop where
  large : 2 ≤ r
  scale : 1 ≤ s
  dim : (Fintype.card n : ℝ) ≤ s
  room : s ≤ r
  positive : 0 ≤ ε
  accuracy : ε ≤ (r ^ 100)⁻¹
  matrices : ∀ U, (s * opBound hB + (∑ i, opBound (hA U i)) + s * ε) * Fintype.card n ≤ r

variable {hA : ∀ U i, (A U i).IsHermitian} {hB : B.IsHermitian}

private def make (size : SizeBounds hA hB ε s r) (U : Ω)
    {α β t u : ℝ} {x : ι → ℝ} {Y Z : Matrix n n ℝ}
    (p : Normalized (A U) B b ε α β x t u Y Z) (ha : α ≤ s) (hb : β ≤ s) :
    Witness (A U) B b s r where
  x := x
  t := t
  u := u
  Y := Y
  Z := Z
  norm_x := p.norm_x
  t_range := ⟨p.t_bound.1, p.t_bound.2.trans ha⟩
  u_range := ⟨p.u_bound.1, p.u_bound.2.trans hb⟩
  psd_Y := p.psd_Y
  psd_Z := p.psd_Z
  diag := p.diag
  err := by
    have hn := size.dim.trans size.room
    refine p.precision size.large size.accuracy size.positive hn (ha.trans size.room)
      (hb.trans size.room) ?_ (p.y_bound.trans hn)
    refine (Normalized.z_bound (hA U) hB p).trans (le_trans ?_ (size.matrices U))
    have h0 : 0 ≤ opBound hB := (abs_nonneg _).trans
      (Finset.le_sup' (fun i => |hB.eigenvalues i|) (Finset.mem_univ (Classical.arbitrary n)))
    exact mul_le_mul_of_nonneg_right (add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right (p.t_bound.2.trans ha) h0) le_rfl)
      (mul_le_mul_of_nonneg_right ha size.positive)) (by positivity)

theorem simultaneous_primal [Nonempty ι] (size : SizeBounds hA hB ε s r)
    (i : ι) (hb : ε < |b i|)
    (margin : ∀ U, (Fintype.card n : ℝ) * (|b i| + opBound (hA U i)) ≤ s * (|b i| - ε))
    (bad : ∀ U, |fP (hA U) b| ≤ ε) :
    ∃ w : ∀ U, Witness (A U) B b s r, (∀ U, (w U).t = 0) ∧ Cross w := by
  let p := fun U => Classical.choice (primal_contact (hA U) (bad U))
  have hβ (U) := PrimalContact.scale_le (hA U) (p U) i hb (margin U)
  let w := fun U => make size U (PrimalContact.normalized (hA U) (p U) B i hb) size.scale (hβ U)
  refine ⟨w, fun _ => rfl, ?_⟩
  intro U V
  refine (PrimalContact.normalized_cross (hA U) (p U) (p V) i hb).trans ?_
  have h := cross_precision size.large size.accuracy zero_le_one
    (inv_nonneg.mpr (PrimalContact.diag_pos (hA U) (p U) i hb).le)
    (size.scale.trans size.room) ((hβ U).trans size.room)
  rwa [one_mul] at h

theorem simultaneous_dual (size : SizeBounds hA hB ε s r) (b : ι → ℝ)
    (hb : ε < -leastEig hB)
    (margin : ∀ U, (∑ i, opBound (hA U i)) ≤ s * (-leastEig hB - ε))
    (bad : ∀ U, |fD (hA U) hB| ≤ ε) :
    ∃ w : ∀ U, Witness (A U) B b s r, (∀ U, (w U).u = 0) ∧ Cross w := by
  let p := fun U => Classical.choice (dual_contact (hA U) hB (bad U))
  have hα (U) := DualContact.xScale_le (hA U) hB (p U) hb size.scale (margin U)
  have hβ (U) := (p U).yScale_le.trans size.dim
  let w := fun U => make size U (DualContact.normalized (hA U) hB (p U) b hb) (hα U) (hβ U)
  refine ⟨w, fun _ => rfl, ?_⟩
  intro U V
  refine ((p U).normalized_cross (p V)).trans ?_
  exact cross_precision size.large size.accuracy (inv_nonneg.mpr (norm_nonneg _))
    (inv_nonneg.mpr (p U).diag_pos.le) ((hα V).trans size.room) ((hβ U).trans size.room)

end SmoothedSDP.Contact
