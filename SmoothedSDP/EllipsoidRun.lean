import SmoothedSDP.EllipsoidStep
import SmoothedSDP.EllipsoidInvariant
import SmoothedSDP.EllipsoidVolume

/-! Iterating the rational update with the prescribed precision and step count. -/
noncomputable section
namespace SmoothedSDP.Ellipsoid
open Matrix

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K]
  {b t : ℕ} {s : State K}

private theorem cast_error (p : ℕ) (q : ℚ) :
    |(round p q : ℝ) - (q : ℝ)| ≤ lower p := by
  unfold lower
  have h := (Rat.cast_le (K := ℝ)).mpr (round_error p q)
  simpa using h

omit [DecidableEq K] [Nonempty K] in
theorem emb_mul (A : Matrix K K ℚ) (v : K → ℚ) :
    embed (A *ᵥ v) = realMat A *ᵥ embed v := by
  ext i
  simp [embed,realMat,mulVec,dotProduct]

omit [DecidableEq K] [Nonempty K] in
theorem center_round (s : State K) (b : ℕ) (g : K → ℚ) (i : K) :
    |embed (update b s g).z i - (embed s.z i - (eta (Fintype.card K) : ℝ) *
      (realMat s.A *ᵥ embed (normalized s.A g)) i)| ≤ lower (precision (Fintype.card K) b) := by
  rw [← emb_mul]
  simp only [embed,update]
  simpa only [Rat.cast_sub,Rat.cast_mul] using
    cast_error (precision (Fintype.card K) b) (s.z i - eta (Fintype.card K) *
      (s.A *ᵥ normalized s.A g) i)

omit [DecidableEq K] [Nonempty K] in
theorem shape_round (s : State K) (b : ℕ) (g : K → ℚ) (i j : K) :
    let e : ℝ := eta (Fintype.card K)
    let u := realMat s.A *ᵥ embed (normalized s.A g)
    |realMat (update b s g).A i j - ((1+5*e^2)*realMat s.A i j - e*u i*u j)| ≤
      lower (precision (Fintype.card K) b) := by
  rw [← emb_mul]
  let e := eta (Fintype.card K)
  let v := s.A *ᵥ normalized s.A g
  have he := cast_error (precision (Fintype.card K) b) ((1+5*e^2)*s.A i j - e*v i*v j)
  push_cast at he
  exact he

omit [DecidableEq K] [Nonempty K] in
theorem symmetric_step (g : K → ℚ) (hs : Bounds b t s) : (realMat (update b s g).A).IsSymm := by
  have hh : s.A.IsSymm := by
    ext i j
    apply Rat.cast_injective (α := ℝ)
    exact (isHermitian_iff_isSymm.mp hs.pd.isHermitian).apply i j
  ext i j
  simp only [realMat,update,Matrix.transpose_apply,Matrix.map_apply,Matrix.of_apply,hh.apply j i]
  rw [mul_right_comm (eta (Fintype.card K))]

theorem advance (g : K → ℚ) (hs : Bounds b t s) (ht : t ≤ steps (Fintype.card K) b) :
    Bounds b (t+1) (update b s g) ∧
    (g ≠ 0 → (realMat (update b s g).A).det ≤
      (1 - (eta (Fintype.card K) : ℝ)/32) * (realMat s.A).det) ∧
    ∀ y, Inside s y → embed g ⬝ᵥ (y - embed s.z) < 0 → Inside (update b s g) y := by
  have hn : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have he : 0 < (eta (Fintype.card K) : ℝ) := by rw [eta_cast]; positivity
  have he' : (eta (Fintype.card K) : ℝ) ≤ 1 / 1024 := by
    rw [eta_cast]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨hp,hl,hu,hc,hz,hy⟩ := step hs.pd (normalize_upper hs.pd g) he he'
    (lower_pos _).le (lower_pos t) (lower_le t) (upper_ge b t) hs.lo hs.hi
    (small Fintype.card_pos ht) (symmetric_step g hs) (center_round s b g) (shape_round s b g)
  refine ⟨⟨hp,by rw [lower_succ]; exact hl,by rw [upper_succ]; exact hu,?_⟩,?_,?_⟩
  · intro i
    have h1 := abs_le.mp (center_round s b g i)
    have h2 := abs_le.mp (hs.center i)
    have h3 := (abs_le.mp (hz i))
    have h4 := mul_le_mul_of_nonneg_left h3.2 he.le
    have h5 := mul_le_mul_of_nonneg_left h3.1 he.le
    have h6 := upper_ge b t
    have h7 := mul_le_mul_of_nonneg_right he' (show 0 ≤ upper b t by linarith)
    rw [upper_succ,abs_le]
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2,h4,h5,h6,h7,
      lower_le (precision (Fintype.card K) b)]
  · intro hg
    exact contract hs.pd hp (eta_cast _) (normalize_bounds hs.pd hg).2.1 hc
  · intro y hi hcut
    have hg : g ≠ 0 := by
      intro h
      have hz : embed g = 0 := by ext; simp [embed,h]
      simp [hz] at hcut
    have hq := (normalize_bounds hs.pd hg).1
    have hn' : embed (normalized s.A g) = (scale (g ⬝ᵥ (s.A *ᵥ g)) : ℝ) • embed g := by
      ext; simp [embed,normalized]
    refine hy y hi ?_
    rw [hn',smul_dotProduct,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hq.le) hcut.le

theorem run_bounds (g : (K → ℚ) → K → ℚ) (ht : t ≤ steps (Fintype.card K) b) :
    Bounds b t (run b g t) := by
  induction t with
  | zero => exact start_bounds K b
  | succ t ih => exact (advance _ (ih (by omega)) (by omega)).1

end SmoothedSDP.Ellipsoid
