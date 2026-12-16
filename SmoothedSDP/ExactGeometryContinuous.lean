import SmoothedSDP.ExactGeometryBase
import SmoothedSDP.Contact

/-! The least eigenvalue is a minimum over density matrices. Continuity of both
extrema follows by taking extrema of continuous functions on fixed compact sets. -/
noncomputable section
namespace SmoothedSDP.Exact

open Matrix Sign
open scoped Matrix.Norms.Elementwise
variable {n m : ℕ}

private def density (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {Y | Y.PosSemidef ∧ Y.trace = 1}

private theorem compact_density (n : ℕ) : IsCompact (density n) := by
  have hc : IsClosed {Y : Matrix (Fin n) (Fin n) ℝ | Y.PosSemidef} := by
    simp_rw [posSemidef_iff_dotProduct_mulVec, IsHermitian, Set.setOf_and, Set.setOf_forall]
    exact (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).inter
      (isClosed_iInter fun _ => isClosed_le continuous_const
        (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))
  have hclosed : IsClosed (density n) := hc.inter
    (isClosed_eq continuous_id.matrix_trace continuous_const)
  refine (isCompact_closedBall 0 1).of_isClosed_subset hclosed ?_
  rintro Y ⟨hp, ht⟩
  rw [mem_closedBall_zero_iff]
  exact (Contact.entryNorm_le_trace hp).trans ht.le

private theorem density_nonempty (n : ℕ) [NeZero n] : (density n).Nonempty := by
  refine ⟨diagonal (Pi.single (0 : Fin n) (1 : ℝ)), ?_, ?_⟩
  · apply posSemidef_diagonal_iff.mpr
    intro j
    rw [Pi.single_apply]; split <;> simp
  · simp [Pi.single_apply]

private theorem least_eq [NeZero n] {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) :
    leastEig hM = sInf ((fun Y => (M * Y).trace) '' density n) := by
  have hc : Continuous (fun Y => (M * Y).trace) :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  obtain ⟨X, ⟨hX,htr⟩, he, hmin⟩ :=
    (compact_density n).exists_sInf_image_eq_and_le (density_nonempty n) hc.continuousOn
  rw [he]
  apply le_antisymm
  · have ht := trace_product_nonneg ((shift_iff hM (leastEig hM)).mpr le_rfl) hX
    rw [Matrix.sub_mul, Matrix.smul_mul, one_mul, trace_sub, trace_smul, htr, smul_eq_mul,
      mul_one, sub_nonneg] at ht
    exact ht
  rw [← shift_iff, posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM.sub (isHermitian_one.smul (star_trivial _)), fun v => ?_⟩
  by_cases heq : v = 0
  · simp [heq]
  let d := v ⬝ᵥ star v
  have hd : 0 < d := dotProduct_self_star_pos_iff.mpr heq
  have ht := hmin _ ⟨(posSemidef_vecMulVec_self_star v).smul (inv_pos.mpr hd).le,
    by rw [trace_smul, trace_vecMulVec, smul_eq_mul]; exact inv_mul_cancel₀ hd.ne'⟩
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hd,
    mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at ht
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
    sub_nonneg, dotProduct_comm (star v) v]
  exact ht

theorem least_continuous [NeZero n] {E : Type} [TopologicalSpace E]
    {M : E → Matrix (Fin n) (Fin n) ℝ} (hs : ∀ z, (M z).IsHermitian) (hc : Continuous M) :
    Continuous (fun z => leastEig (hs z)) := by
  simp_rw [least_eq]
  apply (compact_density n).continuous_sInf
  exact ((hc.comp continuous_fst).matrix_mul continuous_snd).matrix_trace

theorem boxVal_eq [NeZero n] {B : Matrix (Fin n) (Fin n) ℝ} {Y : InputTuple n m}
    (hB : B.IsHermitian) (hY : ∀ i, (Y i).IsHermitian) :
    boxVal B Y = sSup ((fun x => leastEig (hB.add (pencil_symm hY x))) ''
      {x : Fin m → ℝ | ‖x‖ ≤ 1}) := by
  have hm := boxVal_max hB hY
  have hl (x : Fin m → ℝ) (hx : ‖x‖ ≤ 1) :
      leastEig (hB.add (pencil_symm hY x)) ≤ boxVal B Y :=
    hm.2 ⟨x, hx, (shift_iff _ _).mpr le_rfl⟩
  symm
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨x, hx, he⟩ := hm.1
    exact ⟨x, hx, le_antisymm (hl x hx) ((shift_iff _ _).mp he)⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hl x hx

private theorem continuous_border {E : Type} [TopologicalSpace E]
    {z : E → ℝ} {H : E → Matrix (Fin n) (Fin n) ℝ}
    (hz : Continuous z) (hH : Continuous H) :
    Continuous (fun a => border (z a) (H a)) := by
  apply continuous_matrix
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [border, of_apply, Fin.cons_zero, Fin.cons_succ]
  · exact hz
  · exact continuous_const
  · exact continuous_const
  · exact hH.matrix_elem _ _

theorem val_continuous {A : Matrix (Fin n) (Fin n) ℝ} {X : InputTuple n m}
    (hA : A.IsHermitian) (b : Fin m → ℝ) (hX : ∀ i, (X i).IsHermitian) (dual : Bool) :
    Continuous (val A b X dual) := by
  have he (t : ℝ) := boxVal_eq (base_symm hA dual t) (rows_symm b hX dual t)
  change Continuous (fun t => boxVal (base A dual t) (rows b X dual t))
  simp_rw [he]
  apply (unit_compact m).continuous_sSup
  apply least_continuous
  apply Continuous.add
  · apply continuous_border continuous_const
    cases dual
    · exact continuous_const
    · exact continuous_fst.smul continuous_const
  · apply continuous_finsetSum
    intro i _
    apply ((continuous_apply i).comp continuous_snd).smul
    cases dual
    · apply continuous_border continuous_const
      exact continuous_const.sub ((continuous_fst.mul continuous_const).smul continuous_const)
    · exact continuous_const

end SmoothedSDP.Exact
