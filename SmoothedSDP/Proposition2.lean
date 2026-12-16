import SmoothedSDP.HighProfile

/-!
# Proposition 2 for arbitrary rational centers

An explicit choice of absolute constants is c = 1/10¹⁰, m₀ = 10¹⁰
and C₀ = 10⁸. These values are only sufficient. The input length
includes the independent random bits as in (3).
-/
noncomputable section
namespace SmoothedSDP
open Contact Sign Matrix

/-- A fixed set of thresholds for every input. Only the bit cutoff C
for Theorem 1 uses the exact decision exponent K. -/
def verifiedThresholds (K : ℕ) : Thresholds 200000 K (fun _ => 0) where
  ξ := 720 / 10000000000
  m₀ := 10000000000
  C₀ := 100000000
  C := 100000000 + 20000000000 * K
  pos := by norm_num
  small := by norm_num
  tiny := by norm_num
  large := by norm_num
  width := by norm_num
  enough := by norm_num
  absorb := by norm_num
  cancel := by
    apply max_le
    · exact le_add_of_nonneg_right (by positivity)
    · linarith

variable {n m N ℓ K : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {B : ℝ} {sufficient : ℝ → ℝ}

/-- Generic thresholds. All three rows of Lemma 5 are theorems. -/
theorem proposition2_at (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)
    (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ) :
    prob (badGrid hA h₀ b dual N ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ / 720 * m)) := by
  refine proposition2_after_vector hA h₀ b t hB dual hdim hnN hmN hℓ hbase hfixed hb hp hd
    hcut hgrid ?_
  exact fun w hc _ => t.high hB hdim hmN hℓ hcut hgrid w hc

/-- Both inequalities of (7), for the uniform product of the upper
triangular grids. The parameters are the fixed rational input and its
dimensions. There is no hypothesis on contacts or algorithms. -/
theorem proposition2 (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
    (hA : ∀ i, (realTuple A i).IsHermitian)
    (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (hdim : m < n * (n + 1) / 2) (hcut : 10000000000 ≤ m)
    (hgrid : (n : ℝ) ^ (100000000 : ℝ) ≤ (2 : ℝ) ^ ℓ) :
    let ε := precision n (gridSize A₀ b A ℓ)
    let tail := ((2 : ℝ) ^ ℓ) ^ (-((1 / 10000000000 : ℝ) * m))
    (b ≠ 0 → prob (exceptional (fun U : Perturbation n m ℓ =>
      fP (symmetric hA U) (fun i => (b i : ℝ))) ε) ≤ tail) ∧
    (¬ (A₀.map (Rat.cast : ℚ → ℝ)).PosSemidef →
      prob (exceptional (fun U : Perturbation n m ℓ => fD (symmetric hA U) h₀) ε) ≤ tail) := by
  let v := fun i => (b i : ℝ)
  let t := verifiedThresholds 0
  obtain ⟨hnN,hmN,hℓ,hbase,hfixed,hb⟩ :=
    gridSize_bounds A₀ b A (NeZero.pos n) (NeZero.pos m) (le_refl (gridSize A₀ b A ℓ))
  have ht : t.ξ / 720 = 1 / 10000000000 := by
    change (720 / 10000000000 : ℝ) / 720 = _
    norm_num
  have h (dual : Bool) (hp : dual = false → v ≠ 0)
      (hd : dual = true → ¬ (A₀.map (Rat.cast : ℚ → ℝ)).PosSemidef) :=
    proposition2_at hA h₀ v t le_rfl dual hdim hnN hmN hℓ hbase hfixed hb hp hd hcut hgrid
  simp only [ht] at h
  constructor
  · intro hne
    have hv : v ≠ 0 := by
      intro he
      apply hne
      funext i
      exact Rat.cast_injective (α := ℝ) ((congrFun he i).trans Rat.cast_zero.symm)
    exact h false (fun _ => hv) (by simp)
  · intro hpsd
    exact h true (by simp) (fun _ => hpsd)

end SmoothedSDP
