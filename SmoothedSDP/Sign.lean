import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Section 2.1. The norm on a finite product of reals is the sup norm.
For the primal negative-sign implication we separate the point b from the
image of the PSD cone. This image need not be closed, so we only seek a
weak separator, and handle a proper linear span separately. -/

namespace SmoothedSDP.Sign

open Matrix
noncomputable section

variable {ι n : Type*} [Fintype ι] [Fintype n]

/-- The constraint vector, with the trace pairing. -/
def constraints (A : ι → Matrix n n ℝ) (X : Matrix n n ℝ) : ι → ℝ :=
  fun i => (A i * X).trace

/-- The adjoint pencil. -/
def pencil (A : ι → Matrix n n ℝ) (x : ι → ℝ) : Matrix n n ℝ := ∑ i, x i • A i

def Primal (A : ι → Matrix n n ℝ) (b : ι → ℝ) : Prop :=
  ∃ X, X.PosSemidef ∧ constraints A X = b

def Dual (A : ι → Matrix n n ℝ) (B : Matrix n n ℝ) : Prop :=
  ∃ x, (B + pencil A x).PosSemidef

theorem trace_pencil (A : ι → Matrix n n ℝ) (x : ι → ℝ) (X : Matrix n n ℝ) :
    (pencil A x * X).trace = x ⬝ᵥ constraints A X := by
  simp only [pencil, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    constraints, dotProduct, smul_eq_mul]

omit [Fintype n] in
theorem pencil_smul (A : ι → Matrix n n ℝ) (x : ι → ℝ) (c : ℝ) :
    pencil A (c • x) = c • pencil A x := by
  simp only [pencil, Pi.smul_apply, Finset.smul_sum, smul_eq_mul, mul_smul]

omit [Fintype n] in
theorem pencil_symm {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsHermitian)
    (x : ι → ℝ) : (pencil A x).IsHermitian := by
  simp only [pencil, IsHermitian, conjTranspose_sum, conjTranspose_smul,
    star_trivial, fun i => (hA i).eq]

theorem trace_product_nonneg {M X : Matrix n n ℝ}
    (hM : M.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (M * X).trace := by
  obtain ⟨k, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hX
  rw [Matrix.mul_sum, trace_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  exact hM.dotProduct_mulVec_nonneg _

omit [Fintype ι] in
private theorem separate_cone [Finite ι] {S : Set (ι → ℝ)}
    (hc : Convex ℝ S) (hz : 0 ∈ S)
    (hs : ∀ y ∈ S, ∀ c : ℝ, 0 ≤ c → c • y ∈ S)
    {b : ι → ℝ} (hb : b ∉ S) :
    ∃ f : Module.Dual ℝ (ι → ℝ), f ≠ 0 ∧ f b ≤ 0 ∧ ∀ y ∈ S, 0 ≤ f y := by
  letI := Fintype.ofFinite ι
  by_cases hspan : Submodule.span ℝ S = ⊤
  · have hint : (interior S).Nonempty := by
      rw [hc.interior_nonempty_iff_affineSpan_eq_top]
      apply (AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨0, subset_affineSpan ℝ S hz⟩).mp
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hz]
      simpa using hspan
    obtain ⟨f, hf, hsep⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hc (fun h => hb (interior_subset h)) hint
    have hfb : 0 ≤ f b := by simpa using hsep 0 hz
    refine ⟨-f.toLinearMap, neg_ne_zero.mpr ?_, neg_nonpos.mpr hfb, ?_⟩
    · intro heq
      exact hf (ContinuousLinearMap.ext fun x => LinearMap.congr_fun heq x)
    intro y hy
    change 0 ≤ -(f y)
    rw [neg_nonneg]
    by_contra! hpos
    have h := hsep _ (hs y hy ((f b + 1) / f y) (by positivity))
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at h
    linarith
  · obtain ⟨f, hmem, hf⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.dualAnnihilator_eq_bot_iff.mp hspan)
    have hzero : ∀ y ∈ S, f y = 0 :=
      fun y hy => (Submodule.mem_dualAnnihilator _).mp hmem y (Submodule.subset_span hy)
    rcases le_total (f b) 0 with h | h
    · exact ⟨f, hf, h, fun y hy => (hzero y hy).ge⟩
    · exact ⟨-f, neg_ne_zero.mpr hf, neg_nonpos.mpr h,
        fun y hy => neg_nonneg.mpr (hzero y hy).le⟩

/-- A weak certificate always exists for an infeasible real SDP.
The inequality with b is non-strict, including for weak infeasibility. -/
theorem primal_certificate {A : ι → Matrix n n ℝ} (hA : ∀ i, (A i).IsHermitian)
    {b : ι → ℝ} (hb : ¬ Primal A b) :
    ∃ x : ι → ℝ, ‖x‖ = 1 ∧ (pencil A x).PosSemidef ∧ x ⬝ᵥ b ≤ 0 := by
  let S : Set (ι → ℝ) := { y | Primal A y }
  have hz : 0 ∈ S := ⟨0, .zero, by ext i; simp [constraints]⟩
  have hc : Convex ℝ S := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ u v hu hv _
    refine ⟨u • X + v • Y, (hX.smul hu).add (hY.smul hv), ?_⟩
    ext i
    simp [constraints, mul_add, Matrix.mul_smul]
  have hs : ∀ y ∈ S, ∀ c : ℝ, 0 ≤ c → c • y ∈ S := by
    rintro _ ⟨X, hX, rfl⟩ c hc'
    refine ⟨c • X, hX.smul hc', ?_⟩
    ext i
    simp [constraints, Matrix.mul_smul]
  obtain ⟨f, hf, hfb, hsep⟩ := separate_cone hc hz hs hb
  let x := fun i => f (Pi.basisFun ℝ ι i)
  have hx (y : ι → ℝ) : x ⬝ᵥ y = f y := by
    have h := congrArg f ((Pi.basisFun ℝ ι).sum_repr y)
    simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, dotProduct, x]
      using h
  have hx0 : x ≠ 0 := by
    intro heq
    exact hf (LinearMap.ext fun y => by rw [← hx y, heq, zero_dotProduct]; rfl)
  have hp : (pencil A x).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨pencil_symm hA _, fun v => ?_⟩
    have h := hsep _ ⟨_, posSemidef_vecMulVec_self_star v, rfl⟩
    rwa [← hx, ← trace_pencil, mul_vecMulVec, trace_vecMulVec, dotProduct_comm] at h
  refine ⟨‖x‖⁻¹ • x, ?_, ?_, ?_⟩
  · simpa using norm_smul_inv_norm (𝕜 := ℝ) hx0
  · rw [pencil_smul]
    exact hp.smul (by positivity)
  · rw [smul_dotProduct, hx, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfb

variable [DecidableEq n] [Nonempty n]

/-- The least real eigenvalue of a real symmetric matrix. -/
def leastEig {M : Matrix n n ℝ} (hM : M.IsHermitian) :=
  Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues

open Unitary in
theorem shift_iff {M : Matrix n n ℝ} (hM : M.IsHermitian) (r : ℝ) :
    (M - r • (1 : Matrix n n ℝ)).PosSemidef ↔ r ≤ leastEig hM := by
  let U := hM.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) U
  have heq : M - r • (1 : Matrix n n ℝ) =
      F (diagonal (RCLike.ofReal ∘ hM.eigenvalues) - r • 1) := by
    rw [map_sub, map_smul, map_one]
    exact congrArg (· - r • (1 : Matrix n n ℝ)) hM.spectral_theorem
  have hd : r • (1 : Matrix n n ℝ) = diagonal (fun _ => r) := by
    rw [← diagonal_one, ← diagonal_smul]
    congr 1; ext i; exact mul_one _
  rw [heq, hd, diagonal_sub]
  simp [F, isUnit_coe.posSemidef_star_right_conjugate_iff, leastEig]

theorem nonneg_iff {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    0 ≤ leastEig hM ↔ M.PosSemidef := by
  simpa using (shift_iff hM 0).symm

theorem upper_leastEig {E : Type*} [TopologicalSpace E]
    {M : E → Matrix n n ℝ} (hs : ∀ z, (M z).IsHermitian) (hc : Continuous M) :
    UpperSemicontinuous (fun z => leastEig (hs z)) := by
  rw [upperSemicontinuous_iff_isClosed_preimage]
  intro r
  let L := fun z => M z - r • (1 : Matrix n n ℝ)
  have hl : Continuous L := hc.sub continuous_const
  have hh (z) : (L z).IsHermitian :=
    (hs z).sub (isHermitian_one.smul (by exact star_trivial r))
  change IsClosed {z | r ≤ leastEig (hs z)}
  simp_rw [← shift_iff, posSemidef_iff_dotProduct_mulVec]
  change IsClosed {z | (L z).IsHermitian ∧ ∀ v, 0 ≤ star v ⬝ᵥ (L z *ᵥ v)}
  simp only [hh, true_and, Set.setOf_forall]
  exact isClosed_iInter fun v =>
    isClosed_le continuous_const (continuous_const.dotProduct (hl.matrix_mulVec continuous_const))

omit [Fintype n] [DecidableEq n] [Nonempty n] in
theorem continuous_pencil (A : ι → Matrix n n ℝ) : Continuous (pencil A) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

private theorem max_attained {E : Type*} [TopologicalSpace E]
    {s : Set E} (hc : IsCompact s) (hne : s.Nonempty)
    {f : E → ℝ} (hf : UpperSemicontinuous f) :
    IsGreatest (f '' s) (sSup (f '' s)) := by
  obtain ⟨x, hx, hmax⟩ := (hf.upperSemicontinuousOn _).exists_isMaxOn hne hc
  have h : IsGreatest (f '' s) (f x) := by
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hmax hy
  rw [h.csSup_eq]
  exact h

variable {A : ι → Matrix n n ℝ} {B : Matrix n n ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (hB : B.IsHermitian)

def primalObj (b : ι → ℝ) (x : ι → ℝ) := min (leastEig (pencil_symm hA x)) (-(x ⬝ᵥ b))

def dualObj (z : ℝ × (ι → ℝ)) :=
  leastEig ((hB.smul (k := z.1) (star_trivial _)).add (pencil_symm hA z.2))

/-- Primal sign statistic of the manuscript. -/
def fP (b : ι → ℝ) : ℝ := sSup (primalObj hA b '' {x | ‖x‖ = 1})

/-- Dual sign statistic, with t restricted to the nonnegative half of the sphere. -/
def fD : ℝ := sSup (dualObj hA hB '' {z | ‖z‖ = 1 ∧ 0 ≤ z.1})

theorem dual_attained :
    IsGreatest (dualObj hA hB '' {z | ‖z‖ = 1 ∧ 0 ≤ z.1}) (fD hA hB) := by
  apply max_attained
  · have hs := (isCompact_sphere (0 : ℝ × (ι → ℝ)) 1).inter_right
      (isClosed_le continuous_const continuous_fst (f := fun _ => (0 : ℝ)))
    simpa [Metric.sphere, Set.inter_def] using hs
  · exact ⟨(1, 0), by simp [Prod.norm_def]⟩
  · exact upper_leastEig _ ((continuous_fst.smul continuous_const).add
      ((continuous_pencil A).comp continuous_snd))

variable [Nonempty ι]

theorem primal_attained (b : ι → ℝ) :
    IsGreatest (primalObj hA b '' {x | ‖x‖ = 1}) (fP hA b) := by
  apply max_attained
  · simpa [Metric.sphere] using isCompact_sphere (0 : ι → ℝ) 1
  · simpa [Metric.sphere] using (NormedSpace.sphere_nonempty
      (x := (0 : ι → ℝ))).mpr (show (0 : ℝ) ≤ 1 by norm_num)
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    have he := upper_leastEig (pencil_symm hA) (continuous_pencil A)
    change IsClosed {x | r ≤ min (leastEig (pencil_symm hA x)) (-(x ⬝ᵥ b))}
    simp_rw [le_min_iff]
    exact (he.isClosed_preimage r).inter
      (isClosed_le continuous_const (continuous_id.dotProduct continuous_const).neg)

theorem primal_le (b x : ι → ℝ) (hx : ‖x‖ = 1) :
    min (leastEig (pencil_symm hA x)) (-(x ⬝ᵥ b)) ≤ fP hA b :=
  (primal_attained hA b).2 ⟨x, hx, rfl⟩

omit [Nonempty ι] in
theorem dual_le (z : ℝ × (ι → ℝ)) (hz : ‖z‖ = 1) (ht : 0 ≤ z.1) :
    dualObj hA hB z ≤ fD hA hB :=
  (dual_attained hA hB).2 ⟨z, ⟨hz, ht⟩, rfl⟩

theorem primal_pos {b : ι → ℝ} (h : 0 < fP hA b) : ¬ Primal A b := by
  obtain ⟨x, _, hx⟩ := (primal_attained hA b).1
  rw [← hx, primalObj, lt_min_iff] at h
  have hp := (nonneg_iff (pencil_symm hA x)).mp h.1.le
  rintro ⟨X, hX, rfl⟩
  have ht := trace_product_nonneg hp hX
  rw [trace_pencil] at ht
  exact (neg_pos.mp h.2).not_ge ht

theorem primal_neg {b : ι → ℝ} (h : fP hA b < 0) : Primal A b := by
  by_contra hb
  obtain ⟨x, hx, hp, hb'⟩ := primal_certificate hA hb
  have hmax : primalObj hA b x ≤ fP hA b := (primal_attained hA b).2 ⟨x, hx, rfl⟩
  exact h.not_ge ((le_min ((nonneg_iff _).mpr hp) (neg_nonneg.mpr hb')).trans hmax)

omit [Nonempty ι] in
theorem dual_pos (h : 0 < fD hA hB) : Dual A B := by
  obtain ⟨⟨t, x⟩, ⟨_, ht⟩, hx⟩ := (dual_attained hA hB).1
  rw [← hx, dualObj] at h
  change 0 ≤ t at ht
  rcases ht.eq_or_lt with ht | ht
  · -- With t = 0, scale the strictly positive direction enough to dominate B.
    subst t
    let d := leastEig (pencil_symm hA x)
    have hd : 0 < d := by simpa [d] using h
    let r := leastEig hB
    let c := max 0 (-r) / d
    have hc : 0 ≤ c := div_nonneg (le_max_left _ _) hd.le
    have hc' : 0 ≤ r + c * d := by
      rw [show c * d = max 0 (-r) from div_mul_cancel₀ _ hd.ne']
      linarith [le_max_right (0 : ℝ) (-r)]
    have h₁ := (shift_iff hB r).mpr le_rfl
    have h₂ := ((shift_iff (pencil_symm hA x) d).mpr le_rfl).smul hc
    have h₃ := (PosSemidef.one (n := n) (R := ℝ)).smul hc'
    refine ⟨c • x, ?_⟩
    rw [pencil_smul]
    convert (h₁.add h₂).add h₃ using 1
    module
  · have hp : (t • B + pencil A x).PosSemidef := (nonneg_iff _).mp h.le
    refine ⟨t⁻¹ • x, ?_⟩
    rw [pencil_smul]
    simpa only [smul_add, inv_smul_smul₀ ht.ne'] using hp.smul (inv_nonneg.mpr ht.le)

omit [Nonempty ι] in
theorem dual_neg (h : fD hA hB < 0) : ¬ Dual A B := by
  rintro ⟨x, hx⟩
  let z : ℝ × (ι → ℝ) := (1, x)
  have hz : z ≠ 0 := by simp [z]
  let c := ‖z‖⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hmem : ‖c • z‖ = 1 ∧ 0 ≤ (c • z).1 := by
    refine ⟨?_, ?_⟩
    · simpa [c] using norm_smul_inv_norm (𝕜 := ℝ) hz
    · simpa [z] using hc
  have hmax : dualObj hA hB (c • z) ≤ fD hA hB := (dual_attained hA hB).2 ⟨_, hmem, rfl⟩
  apply h.not_ge
  apply le_trans _ hmax
  rw [dualObj, nonneg_iff]
  change ((c * 1) • B + pencil A (c • x)).PosSemidef
  rw [mul_one, pencil_smul, ← smul_add]
  exact hx.smul hc

omit [Fintype ι] [DecidableEq n] [Nonempty n] [Nonempty ι] in
theorem primal_trivial (A : ι → Matrix n n ℝ) : Primal A 0 :=
  ⟨0, .zero, by ext i; simp [constraints]⟩

omit [Fintype n] [DecidableEq n] [Nonempty n] [Nonempty ι] in
theorem dual_trivial (A : ι → Matrix n n ℝ) (h : B.PosSemidef) : Dual A B :=
  ⟨0, by simpa [pencil]⟩

end
end SmoothedSDP.Sign
