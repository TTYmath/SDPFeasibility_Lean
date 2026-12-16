import SmoothedSDP.Lemma10
import SmoothedSDP.Grid

/-!
# Lemma 10 on a product of translated integer grids

A fixed direction of Euclidean norm at least one has a coordinate that
gives a one-row short-interval bound of 1/H. Applying this to every fresh
row permits the direction and offset in the observed tests to be chosen
after all rows are seen. We use the same bound at every precision here.
-/

noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {Ω : Type} [Fintype Ω] {J L n b E H : ℕ}

/-- Uniform law on the same space for each of J rows. -/
def uniformRows (J : ℕ) (Ω : Type) [Fintype Ω] (_ : Fin J) (_ : Ω) : ℝ :=
  1 / (Fintype.card Ω : ℝ)

theorem uniformRows_nonneg (j : Fin J) (z : Ω) : 0 ≤ uniformRows J Ω j z := by
  unfold uniformRows
  positivity

theorem uniformRows_total (Ω : Type) [Fintype Ω] [Nonempty Ω] (j : Fin J) :
    ∑ z, uniformRows J Ω j z = 1 := by
  unfold uniformRows
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]

/-- The mass of a uniform event agrees with the cardinality ratio. -/
theorem mass_uniform (P : Ω → Prop) :
    mass (fun _ => 1 / (Fintype.card Ω : ℝ)) P = Grid.prob P := by
  classical
  unfold mass Grid.prob
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : P x <;> simp [h]

/-- Independent uniform rows give the uniform law on the full row tuple. -/
theorem mass_joint_uniform (P : (Fin J → Ω) → Prop) :
    mass (joint (uniformRows J Ω)) P = Grid.prob P := by
  rw [← mass_uniform]
  have h : joint (uniformRows J Ω) =
      (fun _ : Fin J → Ω => 1 / (Fintype.card (Fin J → Ω) : ℝ)) := by
    funext x
    simp only [joint, uniformRows, prod_const, card_univ, Fintype.card_fin, one_div_pow,
      Fintype.card_fun, Nat.cast_pow]
  rw [h]

private theorem singleton_row (P : Ω → Prop) :
    Grid.prob (fun x : Fin 1 → Ω => ∀ i, P (x i)) = Grid.prob P := by
  rw [← mass_joint_uniform]
  have h := mass_joint (H := Fin 1) (X := fun _ => Ω) (uniformRows 1 Ω) (fun _ => P)
  rw [h, Fin.prod_univ_one]
  exact mass_uniform P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The fresh test at a fixed parameter, deduced from the product grid
estimate with just one row. Each offset and translation can be arbitrary. -/
theorem uniform_interval (hH : 0 < H) (q : ι → ℝ) (v : EuclideanSpace ℝ ι)
    (c : ℝ) {ρ : ℝ} (hv : 1 ≤ ‖v‖)
    (hρ : (Fintype.card ι : ℝ) * (2 * (4 * ρ)) ^ 2 < 1) (j : Fin J) :
    mass (uniformRows J (ι → Fin H) j)
      (fun z => |(∑ k, (q k + (z k).val) * v k) - c| ≤ 4 * ρ) ≤ 1 / (H : ℝ) := by
  let P := fun z : ι → Fin H => |(∑ k, (q k + (z k).val) * v k) - c| ≤ 4 * ρ
  change mass (fun _ => 1 / (Fintype.card (ι → Fin H) : ℝ)) P ≤ _
  rw [mass_uniform, ← singleton_row]
  simpa only [P, Fintype.card_fin, pow_one] using
    Grid.short_intervals (I := Fin 1) hH v hv hρ (fun _ => q) (fun _ => c)

variable {K : ℕ → Type}

/-- A shifted integer row with a parameter-dependent coefficient and
offset. A row consists of independent digits in {0,…,H−1}. -/
def rowResidual (H : ℕ) (q : Fin J → ι → ℝ)
    (v : ∀ i, K i → EuclideanSpace ℝ ι) (f : ∀ i, K i → Fin J → ℝ)
    (i : ℕ) (θ : K i) (j : Fin J) (z : ι → Fin H) : ℝ :=
  (∑ k, (q j k + (z k).val) * v i θ k) - f i θ j

private def rate (H i : ℕ) : ℝ := if i = 0 then 1 else 1 / (H : ℝ)

private theorem uniform_product (hH : 0 < H) (hL : 1 ≤ L) (d : ℕ → ℕ) :
    (∏ a ∈ range L, (rate H (a + 1) / rate H a) ^ (J - d (a + 1))) =
      (1 / (H : ℝ)) ^ (J - d 1) := by
  rw [prod_eq_single 0]
  · simp [rate]
  · intro i _ hi
    simp [rate, hi, inv_mul_cancel₀ (by positivity : (H : ℝ) ≠ 0)]
  · intro h
    exact (h (mem_range.mpr hL)).elim

/-- Independent translated integer rows and an existential fit. All J
observations can contribute to choosing θ. Only the deterministic
description and transfer properties must be verified separately, together
with the norm and interval-size conditions stated here. -/
theorem uniform_integer_rows (q : Fin J → ι → ℝ)
    (v : ∀ i, K i → EuclideanSpace ℝ ι) (f : ∀ i, K i → Fin J → ℝ)
    (d : ℕ → ℕ) (ρ : ℕ → ℝ) (W : ℝ)
    (hn : 2 ≤ n) (hb : 1 ≤ b) (hJ : 1 ≤ J) (hL : 1 ≤ L) (hLn : L ≤ n)
    (hW : 2 ≤ W) (hH : 2 ≤ H) (hmax : (H : ℝ) ≤ W ^ (n ^ 3))
    (hρ : ∀ i, 1 ≤ i → i ≤ L → 0 < ρ i)
    (hdecay : ∀ i, 1 ≤ i → i + 1 ≤ L → ρ (i + 1) ≤ ρ i / 4)
    (hv : ∀ θ : K L, 1 ≤ ‖v L θ‖)
    (hsmall : ∀ h, 1 ≤ h → h ≤ L → (Fintype.card ι : ℝ) * (2 * (4 * ρ h)) ^ 2 < 1)
    (hdesc : ∀ i, 1 ≤ i → i ≤ L → d i < J →
      Description (uniformRows J (ι → Fin H)) (rowResidual H q v f i) (d i) n L b E)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ L → ∀ θ : K (i + 1), ∃ θ' : K i, ∀ j z,
      |rowResidual H q v f i θ' j z - rowResidual H q v f (i + 1) θ j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * ρ i) :
    Grid.prob (fun x : Fin J → ι → Fin H => ∃ θ : K L, ∀ j,
      |(∑ k, (q j k + (x j k).val) * v L θ k) - f L θ j| ≤ ρ L) ≤
        (n : ℝ)^((2 * b + 6) * E * L) * Real.exp ((21 + 5 * (b : ℝ)) * J * (L : ℝ)^2) *
          (1 / (H : ℝ)) ^ (J - d 1) := by
  have hH' : 0 < H := by omega
  haveI : NeZero H := ⟨hH'.ne'⟩
  have h1 : rate H 1 ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hH)
  have hmono : ∀ i k, 1 ≤ i → i ≤ k → k ≤ L → rate H k ≤ rate H i := by
    intro i k hi hik _
    simp [rate, show i ≠ 0 by omega, show k ≠ 0 by omega]
  have hfloor : (W ^ (n ^ 3))⁻¹ ≤ rate H L := by
    rw [rate, if_neg (by omega), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hmax
  have htransfer (i) (hi : 1 ≤ i) (hl : i + 1 ≤ L) (θ : K (i + 1)) :
      ∃ θ' : K i, ∀ j z, 0 < uniformRows J (ι → Fin H) j z →
      |rowResidual H q v f i θ' j z - rowResidual H q v f (i + 1) θ j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * ρ i := by
    obtain ⟨θ', ht⟩ := hmove i hi hl θ
    exact ⟨θ', fun j z _ => ht j z⟩
  have hbound := lemma10 (uniformRows J (ι → Fin H)) (rowResidual H q v f) d ρ (rate H) W
    hn hb hJ hL hLn hW uniformRows_nonneg (uniformRows_total _) hρ hdecay rfl h1 hmono
    hfloor hdesc htransfer
  rw [uniform_product hH' hL d, mass_joint_uniform] at hbound
  refine (Grid.prob_mono ?_).trans hbound
  rintro x ⟨θ, hx⟩
  refine ⟨θ, hx, ?_⟩
  intro j h hh hl
  rw [rate, if_neg (by omega)]
  exact uniform_interval hH' (q j) (v L θ) (f L θ j) (hv θ) (hsmall h hh hl) j

end SmoothedSDP.Multi
