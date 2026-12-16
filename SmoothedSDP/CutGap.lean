import SmoothedSDP.Eigenvalue
import SmoothedSDP.DualSampleClear
import SmoothedSDP.DetEncoding
import SmoothedSDP.ReadRational
import SmoothedSDP.UniformMaximum

/-!
# A rational shift for semidefinite separation

Clearing denominators gives an integer matrix. A bound on the product of
its nonzero eigenvalues shows that the positive shift below preserves a
strictly negative eigenvalue. All arithmetic uses the given matrix word.
-/

namespace SmoothedSDP.Cut

open Finset Matrix

section
variable {J : Type} [Fintype J] (A : Matrix J J ℚ)

private def common : ℕ := ∏ i, ∏ j, (A i j).den

private def envelope : ℚ := 1 + ∑ i, ∑ j, |(common A : ℚ) * A i j|

/-- A shift smaller than the magnitude of every nonzero eigenvalue. -/
def shift : ℚ := 1 / (2 * (common A : ℚ) * envelope A ^ Fintype.card J)

private theorem common_pos : 0 < common A :=
  prod_pos fun _ _ => prod_pos fun _ _ => Rat.den_pos _

private theorem envelope_ge : 1 ≤ envelope A :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem shift_pos : 0 < shift A := by
  have hd := common_pos A
  have hb := zero_lt_one.trans_le (envelope_ge A)
  unfold shift
  positivity

private theorem integral (i j : J) :
    ∃ z : ℤ, ((common A : ℝ) • A.map (Rat.cast : ℚ → ℝ)) i j = (z : ℝ) := by
  have hd : (A i j).den ∣ common A :=
    (dvd_prod_of_mem (fun l => (A i l).den) (mem_univ j)).trans
      (dvd_prod_of_mem (fun k => ∏ l, (A k l).den) (mem_univ i))
  refine ⟨dualInteger (common A) (A i j), ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  exact_mod_cast (dualInteger_cast _ _ hd).symm

variable [DecidableEq J] [Nonempty J]

private theorem eigenvalue_le {M : Matrix J J ℝ} (hM : M.IsHermitian) (i : J) :
    |hM.eigenvalues i| ≤ ∑ j, ∑ k, |M j k| := by
  let x : J → ℝ := ⇑(hM.eigenvectorBasis i)
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun j => |x j|) univ_nonempty
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hj₀ : 0 < |x j| := (abs_pos.mpr hk).trans_le (hj k (mem_univ _))
  have he : (M *ᵥ x) j = hM.eigenvalues i * x j :=
    congrFun (hM.mulVec_eigenvectorBasis i) j
  refine le_trans ?_ (single_le_sum (f := fun j => ∑ k, |M j k|)
    (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j))
  apply le_of_mul_le_mul_right _ hj₀
  rw [← abs_mul, ← he, Finset.sum_mul]
  change |∑ l, M j l * x l| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hj l (mem_univ _)) (abs_nonneg _)

theorem shift_not_psd (hA : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hneg : ¬(A.map (Rat.cast : ℚ → ℝ)).PosSemidef) :
    ¬(A.map (Rat.cast : ℚ → ℝ) + (shift A : ℝ) • (1 : Matrix J J ℝ)).PosSemidef := by
  have hd : 0 < (common A : ℝ) := by exact_mod_cast common_pos A
  have hb : 1 ≤ (envelope A : ℝ) := by exact_mod_cast envelope_ge A
  have hb₀ := zero_lt_one.trans_le hb
  have hD := hA.smul (star_trivial (common A : ℝ))
  have he (i : J) : |hD.eigenvalues i| ≤ (envelope A : ℝ) := by
    refine (eigenvalue_le hD i).trans ?_
    simp only [envelope, Rat.cast_add, Rat.cast_one, Rat.cast_sum, Rat.cast_abs,
      Rat.cast_mul, Rat.cast_natCast, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    exact le_add_of_nonneg_left zero_le_one
  have hg := Spectral.dual_gap hA hneg hd hD (integral A) hb he
  have hlt : (shift A : ℝ) < -Sign.leastEig hA := by
    refine lt_of_lt_of_le ?_ hg
    simp only [shift, Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_natCast, Rat.cast_pow]
    apply one_div_lt_one_div_of_lt (by positivity)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hb (Nat.sub_le _ 1)) hd.le) ?_
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  intro hp
  have hle : -(shift A : ℝ) ≤ Sign.leastEig hA := by
    rw [← Sign.shift_iff, neg_smul, sub_neg_eq_add]
    exact hp
  exact (not_lt_of_ge hle) (lt_neg.mp hlt)

theorem shift_gap (hA : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hneg : ¬(A.map (Rat.cast : ℚ → ℝ)).PosSemidef) :
    ¬(A.map (Rat.cast : ℚ → ℝ) + (shift A : ℝ) • (1 : Matrix J J ℝ)).PosDef :=
  fun hp => shift_not_psd A hA hneg hp.posSemidef

end

open Uniform

/-- Compute the rational shift uniformly for varying finite index types. -/
theorem shift_ready {α : Type} {c : Ctx α} [Closure] [Basic]
    {J : α → Type} [∀ a, Code (J a)] [∀ a, Fintype (J a)]
    {A : ∀ a, Matrix (J a) (J a) ℚ} (hA : ReadyMatrix c A) :
    Q c (fun a => shift (A a)) := by
  have hd : Q c (fun a => (common (A a) : ℚ)) := by
    simp only [common, Nat.cast_prod]
    refine Q.prod hA.keys _ ?_
    intro β d r hr i hi
    refine Q.prod (hA.keys.pull hr) _ ?_
    intro γ e s hs j hj
    exact Fast.apply Words.denominator ((hA.pull (hr.trans hs)).get (hi.pull hs) hj)
      fun _ => ⟨_, rfl, rfl⟩
  have hb : Q c (fun a => envelope (A a)) := by
    unfold envelope
    refine (Q.const c 1).add (Q.sum hA.keys _ ?_)
    intro β d r hr i hi
    refine Q.sum (hA.keys.pull hr) _ ?_
    intro γ e s hs j hj
    exact ((hd.pull (hr.trans hs)).mul
      ((hA.pull (hr.trans hs)).get (hi.pull hs) hj)).abs
  have hp := Q.prod hA.keys (fun a _ => envelope (A a)) fun _ hr _ _ => hb.pull hr
  simp only [prod_const, card_univ] at hp
  exact (Q.const c 1).div (((Q.const c 2).mul hd).mul hp)

end SmoothedSDP.Cut
