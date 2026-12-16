import SmoothedSDP.ReverseScale
import SmoothedSDP.Rates
import SmoothedSDP.Uniform

/-!
# The second-test saving in equation (41)

The reverse tests have one parameter for each as yet untested position.
Summing their gains over the bands costs at most 2e+1 equations. The
remaining overhead depends polynomially on n per parameter and per row.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Finset Real Scales Multi

variable {n m N s b e K : ℕ} {β W : ℝ} {Ω : Type} [Fintype Ω] {Y : ℕ → Type}

/-- A sufficient exponent for the per-record overhead from Lemma 10. -/
def reverseCost (b : ℕ) := 512 * (21 + 5 * b)

/-- Absorb both factors of the explicit finite-stage overhead. -/
theorem reverse_overhead (k : BandShape n m) (b e : ℕ)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hK : K ≤ k.total) :
    overhead n b e K (levels m) ≤ (n : ℝ) ^ (reverseCost b * (e * m + k.total)) := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnexp : (2 * b + 6) * e * levels m ≤ reverseCost b * (e * m) := by
    calc
      _ ≤ (2 * b + 6) * e * (4 * m) := Nat.mul_le_mul_left _ (label_levels_le hm)
      _ = ((2 * b + 6) * 4) * (e * m) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by unfold reverseCost; omega)
  have hexp : exp ((21 + 5 * (b : ℝ)) * K * (levels m : ℝ) ^ 2) ≤
      (n : ℝ) ^ (reverseCost b * k.total) := by
    rw [show (21 + 5 * (b : ℝ)) * K = (((21 + 5 * b) * K : ℕ) : ℝ) by push_cast; rfl,
      exp_nat_mul]
    refine (pow_le_pow_left₀ (exp_pos _).le (exp_levels_sq hm hmn) _).trans ?_
    rw [← pow_mul, ← Nat.mul_assoc]
    exact pow_le_pow_right₀ hn₁ (Nat.mul_le_mul_left _ hK)
  rw [overhead, Nat.mul_add, pow_add]
  exact mul_le_mul (pow_le_pow_right₀ hn₁ hnexp) hexp (exp_pos _).le (by positivity)

/-- The reverse sum in (23), with the final exponent set to zero
after the last band. Natural subtraction gives the positive parts. -/
def secondSaving (k : BandShape n m) (e K : ℕ) (β : ℝ) :=
  Savings.backward (levels m) (reversePsi m β) fun i =>
    K - (m + 1 + e) - (k.total - coreSize n (k.k (i+1)))

/-- The saving in (23) for these rates and dimensions is exactly the
reverse sum in (41). -/
theorem saving_eq_secondSaving (k : BandShape n m) (T : Test Ω K (levels m) n b e W)
    (hα : ∀ i ≤ levels m, T.α i = reversePsi m β (levels m - i))
    (hd : ∀ i, 1 ≤ i → i ≤ levels m → T.d i = reverseDim k e i) :
    T.saving = secondSaving k e K β := by
  let count := fun i => coreSize n (k.k (i + 1))
  let u := fun i => K - (m + 1 + e) - (k.total - count i)
  have hstep (i) (hi : i < levels m) : K - T.d (i + 1) = u (levels m - 1 - i) := by
    rw [hd _ (by omega) hi, reverseDim, show levels m - (i + 1) = levels m - 1 - i by omega]
    exact (Nat.sub_sub _ _ _).symm
  exact T.reverse _ u hα hstep

/-- The bound in (41) needs only a lower bound on the number of original columns. -/
theorem secondSaving_ge (k : BandShape n m) (hβ : 0 ≤ β) (hJ : k.total ≤ K + e) :
    (∑ i ∈ range (levels m), (k.excess i : ℝ) * psi β (depth m) (i+1)) -
      (2 * (e : ℝ) + 1) * (β + 1) ≤ secondSaving k e K β := by
  unfold secondSaving
  have hN (i) (hi : i < levels m) : coreSize n (k.k (i+1)) ≤ k.total := k.core_mono hi
  have hcount (i) (_ : i < levels m) :
      ∑ l ∈ range (i+1), k.excess l = coreSize n (k.k (i+1)) - m := k.excess_sum _
  refine le_trans ?_ (Savings.y_bound (reversePsi_antitone m hβ) (reversePsi_last m β)
    (reversePsi_bounds hβ (levels_pos m)).2 hJ hN hcount)
  apply le_of_eq
  congr 1
  exact sum_congr rfl fun i hi => by rw [reversePsi, if_pos (mem_range.mp hi)]

/-- Sum the gains from all reverse stages. The loss of 2e+1 equations
is uniform over the levels, so it is paid only once. -/
theorem reverse_saving (k : BandShape n m) (T : Test Ω K (levels m) n b e W)
    (hβ : 0 ≤ β) (hJ : k.total ≤ K + e)
    (hα : ∀ i ≤ levels m, T.α i = reversePsi m β (levels m - i))
    (hd : ∀ i, 1 ≤ i → i ≤ levels m → T.d i = reverseDim k e i) :
    (∑ i ∈ range (levels m), (k.excess i : ℝ) * psi β (depth m) (i + 1)) -
      (2 * (e : ℝ) + 1) * (β + 1) ≤ T.saving := by
  rw [saving_eq_secondSaving k T hα hd]
  exact secondSaving_ge k hβ hJ

/-- Apply Lemma 10 with the prescribed rates and parameter counts. -/
theorem reverse_test_bound (k : BandShape n m) (T : Test Ω K (levels m) n b e W)
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hβ : 0 ≤ β) (hK : K ≤ k.total) (hJ : k.total ≤ K + e)
    (hα : ∀ i ≤ levels m, T.α i = reversePsi m β (levels m - i))
    (hd : ∀ i, 1 ≤ i → i ≤ levels m → T.d i = reverseDim k e i) :
    mass (joint T.w) T.event ≤ k.secondRate e (reverseCost b) W β := by
  have hw := one_le_two.trans T.base
  have hw₀ := zero_lt_one.trans_le hw
  refine T.bound.trans (mul_le_mul (reverse_overhead k b e hn hm hmn hK)
    (rpow_le_rpow_of_exponent_le hw ?_) (by positivity) (by positivity))
  exact (neg_le_neg (reverse_saving k T hβ hJ hα hd)).trans_eq (neg_sub _ _)


/-- Reverse-band test estimate with all scalar hypotheses discharged.
The input describes the polynomial domains and the deterministic transfer. -/
theorem reverse_bound (k : BandShape n m) (w : Fin K → Ω → ℝ)
    (R : ∀ i, Y i → Fin K → Ω → ℝ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (hb : 1 ≤ b) (hK₁ : 1 ≤ K) (hK : K ≤ k.total)
    (hJ : k.total ≤ K + e) (hW : (n : ℝ) ^ 1000 ≤ W) (hβ : 0 ≤ β) (hle : β ≤ m)
    (hw : ∀ j z, 0 ≤ w j z) (htot : ∀ j, ∑ z, w j z = 1)
    (hdesc : ∀ i, 1 ≤ i → i ≤ levels m → reverseDim k e i < K →
      Description w (R i) (reverseDim k e i) n (levels m) b e)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ levels m → ∀ q : Y (i + 1), ∃ q' : Y i,
      ∀ j z, 0 < w j z → |R i q' j z - R (i + 1) q j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (levels m - i)) :
    mass (joint w) (finalEvent w R (fun i => testRadius N s m (levels m - i))
      (fun i => W ^ (-reversePsi m β (levels m - i))) (levels m)) ≤
        k.secondRate e (reverseCost b) W β := by
  have hm₂ : 2 ≤ m := by omega
  let T : Test Ω K (levels m) n b e W :=
    { K := Y
      w := w
      R := R
      d := reverseDim k e
      ρ := fun i => testRadius N s m (levels m - i)
      α := fun i => reversePsi m β (levels m - i)
      rows := hK₁
      levels := levels_pos m
      scale := levels_le_dim hm hmn
      size := by omega
      degree := hb
      base := reverse_base hn hW
      nonneg := hw
      total := htot
      radius := fun _ _ _ => testRadius_pos _ _ _ _
      decay := reverse_decay N hn hm₂ hmn hs
      start := reversePsi_last m β
      first := reverse_first m hn hW hβ
      increasing := fun _ _ _ hij _ => reversePsi_antitone m hβ (Nat.sub_le_sub_left hij _)
      terminal := reverse_terminal hn hmn hβ hle
      describe := hdesc
      move := hmove }
  exact reverse_test_bound k T hn hm₂ hmn hβ hK hJ (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- The same estimate for independent uniform columns in the second draw. -/
theorem reverse_uniform [Nonempty Ω] (k : BandShape n m) (R : ∀ i, Y i → Fin K → Ω → ℝ)
    (hn : 3 ≤ n) (hm : 512 ^ 2 ≤ m) (hmn : m ≤ n ^ 2)
    (hs : n ^ 100 ≤ s) (hb : 1 ≤ b) (hK₁ : 1 ≤ K) (hK : K ≤ k.total)
    (hJ : k.total ≤ K + e) (hW : (n : ℝ) ^ 1000 ≤ W) (hβ : 0 ≤ β) (hle : β ≤ m)
    (hdesc : ∀ i, 1 ≤ i → i ≤ levels m → reverseDim k e i < K →
      Description (uniformRows K Ω) (R i) (reverseDim k e i) n (levels m) b e)
    (hmove : ∀ i, 1 ≤ i → i + 1 ≤ levels m → ∀ q : Y (i + 1), ∃ q' : Y i,
      ∀ j z, |R i q' j z - R (i + 1) q j z| ≤
        (W ^ (100 * n ^ 4))⁻¹ * testRadius N s m (levels m - i)) :
    Grid.prob (finalEvent (uniformRows K Ω) R (fun i => testRadius N s m (levels m - i))
      (fun i => W ^ (-reversePsi m β (levels m - i))) (levels m)) ≤
        k.secondRate e (reverseCost b) W β := by
  rw [← mass_joint_uniform]
  refine reverse_bound k _ R hn hm hmn hs hb hK₁ hK hJ hW hβ hle uniformRows_nonneg
    (uniformRows_total Ω) hdesc ?_
  intro i hi hiL q
  obtain ⟨q',h⟩ := hmove i hi hiL q
  exact ⟨q',fun j z _ => h j z⟩

end SmoothedSDP.Lattice
