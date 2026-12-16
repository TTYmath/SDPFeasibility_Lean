import SmoothedSDP.InputBounds

/-!
# Bounded face problems for the primal and dual sign statistics

On the unit box, fixing one signed coordinate gives the primal faces.
For the dual statistic t lies in [0,1] and t = 1 gives an additional face.
The variable w is the lower bound on the eigenvalue and, in the primal
case, also on the scalar slack.
-/

noncomputable section
namespace SmoothedSDP
open Sign Matrix Finset

variable {n m : ℕ}

abbrev PrimalFace (m : ℕ) := Fin m × Bool
abbrev DualFace (m : ℕ) := Option (PrimalFace m)

theorem card_primal_faces (m : ℕ) : Fintype.card (PrimalFace m) = 2 * m := by
  simp [PrimalFace, Nat.mul_comm]

theorem card_dual_faces (m : ℕ) : Fintype.card (DualFace m) = 2 * m + 1 := by
  unfold DualFace
  rw [Fintype.card_option, card_primal_faces]

def onPrimalFace (f : PrimalFace m) (x : Fin m → ℝ) : Prop :=
  (∀ j, |x j| ≤ 1) ∧ x f.1 = if f.2 then 1 else -1

def onDualFace (f : DualFace m) (z : ℝ × (Fin m → ℝ)) : Prop :=
  0 ≤ z.1 ∧ z.1 ≤ 1 ∧ (∀ j, |z.2 j| ≤ 1) ∧
    match f with
    | none => z.1 = 1
    | some a => z.2 a.1 = if a.2 then 1 else -1

private theorem unit_box_iff (x : Fin m → ℝ) : ‖x‖ ≤ 1 ↔ ∀ j, |x j| ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Real.norm_eq_abs]

theorem primal_face_iff (x : Fin m → ℝ) : (∃ f, onPrimalFace f x) ↔ ‖x‖ = 1 := by
  constructor
  · rintro ⟨f, hx, hf⟩
    refine le_antisymm ((unit_box_iff x).mpr hx) (le_trans ?_ (norm_le_pi_norm x f.1))
    rw [Real.norm_eq_abs, hf]
    split <;> simp
  · intro hx
    have hb := (unit_box_iff x).mp hx.le
    have hn : ¬ ∀ i, ‖x i‖ < 1 := mt (pi_norm_lt_iff zero_lt_one).mpr hx.not_lt
    obtain ⟨i, hi⟩ := not_forall.mp hn
    rw [Real.norm_eq_abs] at hi
    rcases (abs_eq zero_le_one).mp (le_antisymm (hb i) (le_of_not_gt hi)) with hp | hm
    · exact ⟨(i, true), hb, hp⟩
    · exact ⟨(i, false), hb, hm⟩

theorem dual_face_iff (z : ℝ × (Fin m → ℝ)) :
    (∃ f, onDualFace f z) ↔ ‖z‖ = 1 ∧ 0 ≤ z.1 := by
  constructor
  · rintro ⟨f, ht, ht', hx, hf⟩
    refine ⟨?_, ht⟩
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ht]
    have hb := (unit_box_iff z.2).mpr hx
    cases f with
    | none => exact (max_eq_left (hb.trans (show z.1 = 1 from hf).ge)).trans hf
    | some f =>
      have hu := (primal_face_iff z.2).mp ⟨f, hx, hf⟩
      rw [hu, max_eq_right ht']
  · rintro ⟨hz, ht⟩
    rw [Prod.norm_def, Real.norm_eq_abs, abs_of_nonneg ht] at hz
    obtain ⟨ht', hx⟩ := max_le_iff.mp hz.le
    have hb := (unit_box_iff z.2).mp hx
    rcases le_max_iff.mp hz.ge with ht₁ | hx₁
    · exact ⟨none, ht, ht', hb, le_antisymm ht' ht₁⟩
    · obtain ⟨f, _, hf⟩ := (primal_face_iff z.2).mpr (le_antisymm hx hx₁)
      exact ⟨some f, ht, ht', hb, hf⟩

/-- Feasible objective values in the bounded primal problem on a single face. -/
def primalFaceValues (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) : Set ℝ :=
  {w | |w| ≤ 2 * D ∧ ∃ x, onPrimalFace f x ∧
    (pencil A x - w • 1).PosSemidef ∧ w ≤ -(x ⬝ᵥ b)}

/-- Feasible objective values in the bounded dual problem on a single face. -/
def dualFaceValues (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (f : DualFace m) : Set ℝ :=
  {w | |w| ≤ 2 * D ∧ ∃ z, onDualFace f z ∧ (z.1 • B + pencil A z.2 - w • 1).PosSemidef}

variable [NeZero n] {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (hB : B.IsHermitian) (b : Fin m → ℝ) (D : ℝ)

/-- The union of all bounded primal problems realizes the exact lower
level set of the statistic inside the specified interval. -/
theorem primal_faces_iff [NeZero m] (w : ℝ) :
    (∃ f, w ∈ primalFaceValues A b D f) ↔ |w| ≤ 2 * D ∧ w ≤ fP hA b := by
  constructor
  · rintro ⟨f, hw, x, hf, hm, hs⟩
    exact ⟨hw, (le_min ((shift_iff (pencil_symm hA x) w).mp hm) hs).trans
      (primal_le hA b x ((primal_face_iff x).mp ⟨f, hf⟩))⟩
  · rintro ⟨hw, hf⟩
    obtain ⟨x, hx, hopt⟩ := (primal_attained hA b).1
    obtain ⟨f, hfx⟩ := (primal_face_iff x).mpr hx
    obtain ⟨hm, hs⟩ := le_min_iff.mp (hf.trans_eq hopt.symm)
    exact ⟨f, hw, x, hfx, (shift_iff (pencil_symm hA x) w).mpr hm, hs⟩

/-- For the dual test the only extra face fixes t to one. -/
theorem dual_faces_iff (w : ℝ) :
    (∃ f, w ∈ dualFaceValues A B D f) ↔ |w| ≤ 2 * D ∧ w ≤ fD hA hB := by
  constructor
  · rintro ⟨f, hw, z, hf, hm⟩
    obtain ⟨hz, ht⟩ := (dual_face_iff z).mp ⟨f, hf⟩
    exact ⟨hw, ((shift_iff ((hB.smul (k := z.1) (star_trivial _)).add
      (pencil_symm hA z.2)) w).mp hm).trans (dual_le hA hB z hz ht)⟩
  · rintro ⟨hw, hf⟩
    obtain ⟨z, hz, hopt⟩ := (dual_attained hA hB).1
    obtain ⟨f, hfz⟩ := (dual_face_iff z).mpr hz
    exact ⟨f, hw, z, hfz, (shift_iff ((hB.smul (k := z.1) (star_trivial _)).add
      (pencil_symm hA z.2)) w).mpr (hf.trans_eq hopt.symm)⟩

/-- The largest feasible w over the 2m primal faces equals the primal statistic. -/
theorem primal_faces [NeZero m] (hb : ∀ x, ‖x‖ ≤ 1 → |primalObj hA b x| ≤ D) :
    IsGreatest {w | ∃ f, w ∈ primalFaceValues A b D f} (fP hA b) := by
  refine ⟨(primal_faces_iff hA b D _).mpr ⟨?_, le_rfl⟩,
    fun w hw => ((primal_faces_iff hA b D w).mp hw).2⟩
  obtain ⟨x, hx, hopt⟩ := (primal_attained hA b).1
  rw [← hopt]
  have hu := hb x (show ‖x‖ = 1 from hx).le
  exact hu.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hu) one_le_two)

/-- The largest feasible w over the 2m+1 dual faces equals the dual statistic. -/
theorem dual_faces (hb : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.1 → |dualObj hA hB z| ≤ D) :
    IsGreatest {w | ∃ f, w ∈ dualFaceValues A B D f} (fD hA hB) := by
  refine ⟨(dual_faces_iff hA hB D _).mpr ⟨?_, le_rfl⟩,
    fun w hw => ((dual_faces_iff hA hB D w).mp hw).2⟩
  obtain ⟨z, hz, hopt⟩ := (dual_attained hA hB).1
  rw [← hopt]
  have hu := hb z hz.1.le hz.2
  exact hu.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hu) one_le_two)

/-- The scale in Appendix A for any common bound C on the absolute
entries of the input and the right-hand side. -/
def faceBound (n m : ℕ) (C : ℝ) : ℝ := 4 * n * ((m : ℝ) + 1) * C

variable {C : ℝ}

private theorem box_dot_bound {u v : Fin m → ℝ} (hu : ‖u‖ ≤ 1)
    (hv : ∀ i, |v i| ≤ C) : |u ⬝ᵥ v| ≤ (m : ℝ) * C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, C := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) ((unit_box_iff u).mp hu j)).trans (hv j)
    _ = _ := by simp

omit [NeZero n] in
private theorem box_pencil_bound (hf : ∀ l i j, |A l i j| ≤ C)
    {x : Fin m → ℝ} (hx : ‖x‖ ≤ 1) (i j : Fin n) :
    |pencil A x i j| ≤ (m : ℝ) * C := by
  simp only [pencil, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact box_dot_bound (v := fun l => A l i j) hx (fun l => hf l i j)

private theorem leastEig_entry_bound {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hc : 1 ≤ C) (hb : ∀ i j, |M i j| ≤ ((m : ℝ) + 1) * C) :
    |leastEig hM| ≤ faceBound n m C := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty hM.eigenvalues
  have hle : |leastEig hM| ≤ Contact.opBound hM := by
    rw [leastEig, hi]
    exact le_sup' (fun k => |hM.eigenvalues k|) (mem_univ i)
  refine (hle.trans (opBound_entries hM hb)).trans ?_
  unfold faceBound
  rw [← mul_assoc]
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

/-- On the unit box the bound used by the primal faces follows from
the absolute input entries. -/
theorem primal_box_bound (hc : 1 ≤ C) (hf : ∀ l i j, |A l i j| ≤ C)
    (hb : ∀ i, |b i| ≤ C) (x : Fin m → ℝ) (hx : ‖x‖ ≤ 1) :
    |primalObj hA b x| ≤ faceBound n m C := by
  refine abs_min_le_max_abs_abs.trans (max_le ?_ ?_)
  · refine leastEig_entry_bound (pencil_symm hA x) hc fun i j =>
      (box_pencil_bound hf hx i j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        zero_le_one) (zero_le_one.trans hc))
  · rw [abs_neg]
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    refine (box_dot_bound hx hb).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hc))
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hn]))

/-- The same scale bounds the dual objective on the entire unit box. -/
theorem dual_box_bound (hc : 1 ≤ C) (hf : ∀ l i j, |A l i j| ≤ C)
    (h₀ : ∀ i j, |B i j| ≤ C) (z : ℝ × (Fin m → ℝ)) (hz : ‖z‖ ≤ 1) :
    |dualObj hA hB z| ≤ faceBound n m C := by
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs] at hz
  refine leastEig_entry_bound ((hB.smul (k := z.1) (star_trivial _)).add
    (pencil_symm hA z.2)) hc ?_
  intro i j
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, one_mul, add_comm]
  refine (abs_add_le _ _).trans (add_le_add (box_pencil_bound hf hz.2 i j) ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hz.1).trans (h₀ i j)

private theorem primal_face_nonempty (f : PrimalFace m) : ∃ x, onPrimalFace f x := by
  let c : ℝ := if f.2 then 1 else -1
  exact ⟨fun _ => c, fun _ => by unfold c; split <;> simp, rfl⟩

private theorem dual_face_nonempty (f : DualFace m) : ∃ z, onDualFace f z := by
  cases f with
  | none => exact ⟨(1, 0), zero_le_one, le_rfl, fun j => by simp, rfl⟩
  | some f =>
    obtain ⟨x, hx, hf⟩ := primal_face_nonempty f
    exact ⟨(0, x), le_rfl, zero_le_one, hx, hf⟩

private theorem bounded_face_max {E : Type} [TopologicalSpace E]
    {V : Set E} {g : E → ℝ} {U : Set ℝ} {D : ℝ}
    (hc : IsCompact V) (hne : V.Nonempty) (hg : UpperSemicontinuous g)
    (hb : ∀ x ∈ V, |g x| ≤ D)
    (he : ∀ w, w ∈ U ↔ |w| ≤ 2 * D ∧ ∃ x ∈ V, w ≤ g x) :
    ∃ w, IsGreatest U w := by
  obtain ⟨x, hx, hmax⟩ := (hg.upperSemicontinuousOn _).exists_isMaxOn hne hc
  have hu := hb x hx
  refine ⟨g x, (he _).mpr ⟨hu.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hu)
    one_le_two), x, hx, le_rfl⟩, ?_⟩
  intro w hw
  obtain ⟨_, y, hy, hyw⟩ := (he w).mp hw
  exact hyw.trans (hmax hy)

/-- Every primal face has its own attained maximum. -/
theorem primal_face_max (hb : ∀ x, ‖x‖ ≤ 1 → |primalObj hA b x| ≤ D)
    (f : PrimalFace m) : ∃ w, IsGreatest (primalFaceValues A b D f) w := by
  refine bounded_face_max (V := {x | onPrimalFace f x}) (g := primalObj hA b) (D := D)
    ?_ (primal_face_nonempty f) ?_ (fun x hx => hb x ((unit_box_iff x).mpr hx.1)) ?_
  · refine (isCompact_closedBall 0 1).of_isClosed_subset ?_ ?_
    · have hc : IsClosed {x : Fin m → ℝ | ∀ i, |x i| ≤ 1} := by
        rw [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_le (continuous_apply i).abs continuous_const
      exact hc.inter (isClosed_eq (continuous_apply f.1) continuous_const)
    · exact fun x hx => mem_closedBall_zero_iff.mpr ((unit_box_iff x).mpr hx.1)
  · rw [upperSemicontinuous_iff_isClosed_preimage]
    intro r
    change IsClosed {x | r ≤ min (leastEig (pencil_symm hA x)) (-(x ⬝ᵥ b))}
    simp_rw [le_min_iff]
    exact ((upper_leastEig (pencil_symm hA) (continuous_pencil A)).isClosed_preimage r).inter
      (isClosed_le continuous_const (continuous_id.dotProduct continuous_const).neg)
  · intro w
    simp only [primalFaceValues, Set.mem_setOf_eq, primalObj, le_min_iff,
      fun x => shift_iff (pencil_symm hA x) w]

/-- Every dual face has its own attained maximum, including the face t = 1. -/
theorem dual_face_max (hb : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.1 → |dualObj hA hB z| ≤ D)
    (f : DualFace m) : ∃ w, IsGreatest (dualFaceValues A B D f) w := by
  have hz (z) (hf : onDualFace f z) : ‖z‖ ≤ 1 :=
    ((dual_face_iff z).mp ⟨f, hf⟩).1.le
  refine bounded_face_max (V := {z | onDualFace f z}) (g := dualObj hA hB) (D := D)
    ?_ (dual_face_nonempty f) ?_ (fun z hf => hb z (hz z hf) hf.1) ?_
  · refine (isCompact_closedBall 0 1).of_isClosed_subset ?_
      (fun z hf => mem_closedBall_zero_iff.mpr (hz z hf))
    have hc : IsClosed {z : ℝ × (Fin m → ℝ) | ∀ i, |z.2 i| ≤ 1} := by
      rw [Set.setOf_forall]
      exact isClosed_iInter fun i =>
        isClosed_le ((continuous_apply i).comp continuous_snd).abs continuous_const
    have ht : IsClosed {z : ℝ × (Fin m → ℝ) | 0 ≤ z.1} :=
      isClosed_le continuous_const continuous_fst
    have ht' : IsClosed {z : ℝ × (Fin m → ℝ) | z.1 ≤ 1} :=
      isClosed_le continuous_fst continuous_const
    cases f with
    | none => exact ht.inter (ht'.inter (hc.inter (isClosed_eq continuous_fst continuous_const)))
    | some f => exact ht.inter (ht'.inter (hc.inter
        (isClosed_eq ((continuous_apply f.1).comp continuous_snd) continuous_const)))
  · exact upper_leastEig _ ((continuous_fst.smul continuous_const).add
      ((continuous_pencil A).comp continuous_snd))
  · intro w
    simp only [dualFaceValues, Set.mem_setOf_eq, dualObj,
      fun z : ℝ × (Fin m → ℝ) => shift_iff ((hB.smul (k := z.1) (star_trivial _)).add
        (pencil_symm hA z.2)) w]

end SmoothedSDP
