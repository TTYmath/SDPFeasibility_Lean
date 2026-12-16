import SmoothedSDP.MatrixRow

/-!
# Main reduction after equation (41)

Only the high-profile and vector rows remain in the probability
assumptions. The matrix row and the parameter cutoffs are derived here.
-/
noncomputable section
namespace SmoothedSDP
open Contact Sign Lattice
variable {n m N ℓ K L : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

/-- The two outstanding estimates of Lemma 5. The second field concerns
one fixed rational vector subspace at a time. -/
structure TwoBounds (w : Contacts hA h₀ b dual N ℓ) (ξ B : ℝ) : Prop where
  translation : prob (part (badGrid hA h₀ b dual N ℓ)
    fun U => high (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(ξ * m) / 360)
  vector : ∀ s e u, (false, s, e, u) ∈ labels n m ((2 : ℝ) ^ ℓ) ξ →
    FixedX (fun U => directions (w U)) ((2 : ℝ) ^ ℓ) ξ B N s e u

variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- Conditional version of Proposition 2. No time or accuracy assumptions
on any algorithm are necessary for this probability statement. -/
theorem proposition2_after41 (t : Thresholds B K sufficient) (hB : 62589 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ)
    (tests : ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
      (∀ U, (if dual then (w U).u else (w U).t) = 0) → TwoBounds w t.ξ B) :
    prob (badGrid hA h₀ b dual N ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ / 720 * m)) := by
  obtain ⟨hn,hm,hmn,hw⟩ := t.matrix_range hB hdim hcut hgrid
  obtain ⟨w,hc,hz⟩ := make_contacts hA h₀ b
    (ContactData.of_rational hA h₀ b dual hnN hmN hℓ hbase hfixed hb hp hd)
  have hr := tests w hc hz
  have hW := reverse_base hn (matrix_width hn hw)
  have hw₁ : 1 < (2 : ℝ) ^ ℓ := lt_of_lt_of_le (by norm_num) hW
  have hall : FixedBounds (badGrid hA h₀ b dual N ℓ)
      (fun U => directions (w U)) N ((2 : ℝ) ^ ℓ) t.ξ B :=
    ⟨hr.translation,hr.vector,fun s e u _ =>
      matrix_row w s e u hn hm hmn hnN hmN hℓ (fun i j => (hbase i j).abs_le)
        (fun l i j => (hfixed l i j).abs_le) hw t.pos.le t.small hB⟩
  have hs := t.small
  obtain ⟨counts⟩ := (hall.rows (by omega) hmn hw₁ (by linarith)).counts
    (by omega) (by omega) hmn (widths_le hmn) t.pos (by linarith) hw₁
    (by linarith) (fun U => directions_norm (w U))
  exact counts.tail (by exact_mod_cast (show 2 ≤ n by omega)) hW
    (by exact_mod_cast (show 1 ≤ m by omega)) (by linarith) t.pos t.tiny t.absorb hgrid
    (t.large.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcut) t.pos.le))

/-- Decision and mean cost after proving the complete matrix case. -/
theorem theorem1_after41 (t : Thresholds B K sufficient) (hB : 62589 ≤ B) (dual : Bool)
    {approximation fast exactCost : Perturbation n m ℓ → ℝ}
    {answer : Perturbation n m ℓ → Prop}
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (bits : t.C * Real.logb 2 n ≤ (ℓ : ℝ))
    (err : ∀ U, |approximation U - statistic hA h₀ b dual U| ≤ precision n N / 2)
    (correct : ∀ U, answer U ↔ feasible (perturbed A U) A₀ b dual)
    (hfast : ∀ U, fast U ≤ (2 * (N : ℝ)) ^ L)
    (hexact : ∀ U, exactCost U ≤ (2 * (n : ℝ)) ^ (K * m) * (2 * (N : ℝ)) ^ L)
    (tests : t.m₀ ≤ m → (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ →
      ∀ w : Contacts hA h₀ b dual N ℓ, Cross w →
        (∀ U, (if dual then (w U).u else (w U).t) = 0) → TwoBounds w t.ξ B) :
    (∀ U, (if m < t.m₀ then answer U else
      decision dual (approximation U) (precision n N) (answer U)) ↔
        feasible (perturbed A U) A₀ b dual) ∧
    mean (if m < t.m₀ then exactCost else signCost approximation fast exactCost (precision n N))
      ≤ (2 * (N : ℝ)) ^ (K * t.m₀ + L + 1) := by
  refine theorem1_from_tests (C := reverseCost 8) hA h₀ b t (by linarith)
    (by norm_num [reverseCost]; exact hB) dual hdim hnN hmN hℓ
    hbase hfixed hb hp hd bits err correct hfast hexact ?_
  intro hcut hgrid w hc hz
  obtain ⟨hn,hm,hmn,hw⟩ := t.matrix_range hB hdim hcut hgrid
  have h := tests hcut hgrid w hc hz
  exact ⟨h.translation,h.vector,fun s e u _ =>
    column_test w s e u hn hm hmn hnN hℓ (matrix_width hn hw) t.pos.le t.small⟩

end SmoothedSDP
