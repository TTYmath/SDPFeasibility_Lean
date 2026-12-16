import SmoothedSDP.QEDual

/-!
# Word lengths in the charged dual preparation

The elementary charge is evaluated at a common bit length. The following
certificates cover the dense arrays and the integer operands and temporaries
used in a single update. They apply to any remaining list of layers or
samples in the corresponding folds. A determinant is a separate job and
only its input and output are needed here.
-/

noncomputable section
namespace SmoothedSDP.QE
open Finset

variable {n m M : ℕ}

def Fits (t : ℕ) (z : ℤ) : Prop := z.natAbs.size + 1 ≤ t

private def weightPower (M : ℕ) := (M ^ 2 + M) * M * (M + 1)

private def samplePower (M : ℕ) := (6 * M + 3) * M

private theorem bits_eq (M : ℕ) :
    coeffBits M = M * (M + 1) + samplePower M + weightPower M + 2 := by
  unfold coeffBits samplePower weightPower
  ring

private theorem room (hM : 1 ≤ M) : M ^ 2 + 5 * M + 2 ≤ samplePower M := by
  have ht := Nat.pow_le_pow_right hM (by decide : 1 ≤ 2)
  rw [pow_one] at ht
  unfold samplePower
  ring_nf
  omega

private theorem fit_small {z : ℤ} {a : ℕ} (h : |z| ≤ 2 ^ a)
    (ha : a ≤ samplePower M) : Fits (coeffBits M) z :=
  signed_size h (by rw [bits_eq]; omega)

private theorem fit_weight {z : ℤ} {a : ℕ} (h : |z| ≤ 2 ^ a)
    (ha : a ≤ samplePower M + weightPower M) : Fits (coeffBits M) z :=
  signed_size h (by rw [bits_eq]; omega)

private theorem integer_bound {z : ℕ} (hz : z ≤ M) :
    |(z : ℤ)| ≤ (2 : ℤ) ^ M := by
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast hz.trans Nat.lt_two_pow_self.le

private theorem mul_bound {a b : ℕ} {z w : ℤ} (hz : |z| ≤ 2 ^ a) (hw : |w| ≤ 2 ^ b) :
    |z * w| ≤ 2 ^ (a + b) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hz hw (abs_nonneg _) (by positivity)

private theorem add_bound {a : ℕ} {z w : ℤ} (hz : |z| ≤ 2 ^ a) (hw : |w| ≤ 2 ^ a) :
    |z + w| ≤ 2 ^ (a + 1) := by
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add hz hw)

/-- The tuple counts cover both the sample address and any exponent address. -/
theorem address_size (hn : n ≤ M) (hm : m ≤ M) (k : ℕ)
    (hk : k ≤ Fintype.card (Point n m)) : Fits (coeffBits M) (k : ℤ) := by
  have ht := (hk.trans (point_count hn)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left M (Nat.succ_le_succ hm)))
  apply signed_size (a := M * (M + 1))
  · rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast ht
  · rw [bits_eq]; omega

theorem factorial_size (hM : 1 ≤ M) (hn : n ≤ M) :
    Fits (coeffBits M) (n.factorial : ℤ) := by
  refine fit_small (a := M ^ 2) ?_ (by have := room hM; omega)
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast factorial_bound hn

def UpdateFits (t : ℕ) (y : Point n m) (l : Layer n m) (T : Buffer n m) (u : Point n m) :=
  let d := ((y l.1).val - l.2.val : ℤ)
  let a := if (u l.1).val ≠ 0 then T (lower u l.1) else 0
  let b := (l.2.val : ℤ) * T u
  Fits t (T u) ∧ Fits t a ∧ Fits t d ∧ Fits t ((n.factorial : ℤ) / d) ∧
    Fits t b ∧ Fits t (a - b) ∧ Fits t (update y l T u)

private theorem buffer_bound (hn : n ≤ M) (hm : m ≤ M) (y : Point n m)
    (S : Finset (Layer n m)) (hS : S ⊆ layers y) (u : Point n m) :
    |cell y S (exponent u)| ≤ (2 : ℤ) ^ weightPower M := by
  refine (cell_bound _ _ _).trans (pow_le_pow_right₀ (by decide) ?_)
  have hh := card_le_card hS
  rw [layer_count, mul_comm (m + 1)] at hh
  unfold weightPower
  rw [mul_assoc _ M (M + 1)]
  exact Nat.mul_le_mul (by gcongr) (hh.trans (by gcongr))

theorem update_size (hM : 1 ≤ M) (hn : n ≤ M) (hm : m ≤ M)
    (y : Point n m) (l : Layer n m) (ls : List (Layer n m))
    (hl : (l :: ls).Nodup) (hs : (l :: ls).toFinset ⊆ layers y) (u : Point n m) :
    UpdateFits (coeffBits M) y l (weights y ls).1 u := by
  let T := (weights y ls).1
  let d := ((y l.1).val - l.2.val : ℤ)
  let a := if (u l.1).val ≠ 0 then T (lower u l.1) else 0
  have hr := room hM
  have hprev : ls.toFinset ⊆ layers y := by
    rw [List.toFinset_cons] at hs
    exact (subset_insert _ _).trans hs
  have hT (v : Point n m) : |T v| ≤ (2 : ℤ) ^ weightPower M := by
    unfold T
    rw [(weights_spec y ls (List.nodup_cons.mp hl).2).1]
    exact buffer_bound hn hm _ _ hprev v
  have ha : |a| ≤ (2 : ℤ) ^ weightPower M := by
    unfold a
    split
    · exact hT _
    · rw [abs_zero]; positivity
  have hd : |d| ≤ (2 : ℤ) ^ (M + 1) := by
    rw [pow_succ, mul_two]
    exact (abs_sub _ _).trans (add_le_add
      (integer_bound ((Nat.le_of_lt_succ (y l.1).isLt).trans hn))
      (integer_bound ((Nat.le_of_lt_succ l.2.isLt).trans hn)))
  have hf : |(n.factorial : ℤ) / d| ≤ (2 : ℤ) ^ (M ^ 2) := by
    have h := Int.natAbs_ediv_le_natAbs (n.factorial : ℤ) d
    rw [Int.natAbs_natCast] at h
    rw [← Int.natCast_natAbs]
    exact_mod_cast h.trans (factorial_bound hn)
  have hb := mul_bound (integer_bound ((Nat.le_of_lt_succ l.2.isLt).trans hn)) (hT u)
  have hdiff : |a - (l.2.val : ℤ) * T u| ≤ (2 : ℤ) ^ (M + weightPower M + 1) := by
    rw [pow_succ, mul_two]
    exact (abs_sub _ _).trans (add_le_add
      (ha.trans (pow_le_pow_right₀ (by decide) (Nat.le_add_left _ _))) hb)
  refine ⟨fit_weight (hT _) (by omega), fit_weight ha (by omega), fit_small hd (by omega),
    fit_small hf (by omega), fit_weight hb (by omega), fit_weight hdiff (by omega), ?_⟩
  change Fits _ ((weights y (l :: ls)).1 u)
  rw [(weights_spec y _ hl).1]
  exact cell_size hn hm _ hs _

variable (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (X : RatTuple n m)

theorem denominator_size (hn : 1 ≤ n) (hm : 1 ≤ m) (d : ℕ) (hd : d ∣ dualDen A₀ X) :
    Fits (coeffBits (denseSize A₀ b X)) (d : ℤ) := by
  have ht := room (hn.trans (dims A₀ b X hn hm).1)
  have he := dualDen_le A₀ b X
    (show gridSize A₀ b X 0 ≤ denseSize A₀ b X by simp [gridSize])
  refine fit_small (a := denseSize A₀ b X) ?_ (by omega)
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast (Nat.le_of_dvd (dualDen_pos A₀ X) hd).trans he

/-- Division and multiplication used to clear each input denominator. -/
theorem clear_size {D : ℕ} (hM : 1 ≤ M) (hD : D ≤ 2 ^ M) (q : ℚ)
    (hq : BoundedRational M (q : ℝ)) :
    Fits (coeffBits M) q.num ∧ Fits (coeffBits M) (q.den : ℤ) ∧
      Fits (coeffBits M) ((D / q.den : ℕ) : ℤ) ∧
      |dualInteger D q| ≤ (2 : ℤ) ^ (M + M) := by
  have ht := room hM
  have hn : |q.num| ≤ (2 : ℤ) ^ M := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast ((boundedRational_cast_iff _).mp hq).1
  have hd : |(q.den : ℤ)| ≤ (2 : ℤ) ^ M := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast ((boundedRational_cast_iff _).mp hq).2
  have hdiv : |((D / q.den : ℕ) : ℤ)| ≤ (2 : ℤ) ^ M := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.div_le_self _ _).trans hD
  exact ⟨fit_small hn (by omega), fit_small hd (by omega), fit_small hdiv (by omega),
    mul_bound hdiv hn⟩

def MatrixFits (t : ℕ) (y : Point n m) (i j : Fin n) (S : Finset (Fin m)) : Prop :=
  let D := dualDen A₀ X
  let d := (D : ℤ) * (if i = j then ((y 0).val : ℤ) else 0)
  let c := dualInteger D (A₀ i j)
  let s := ∑ l ∈ S, ((y l.succ).val : ℤ) * dualInteger D (X l i j)
  Fits t d ∧ Fits t c ∧ Fits t s ∧ Fits t (c + s) ∧
    Fits t (matrixAt A₀ X y i j) ∧ ∀ l, Fits t (dualInteger D (X l i j))

theorem matrix_size (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Point n m) (i j : Fin n)
    (S : Finset (Fin m)) : MatrixFits A₀ X (coeffBits (denseSize A₀ b X)) y i j S := by
  let N := denseSize A₀ b X
  have hs : gridSize A₀ b X 0 ≤ N := by simp [N, gridSize]
  obtain ⟨hnN, _, _, h₀, hX, _⟩ := gridSize_bounds A₀ b X hn hm hs
  have hN := hn.trans hnN
  have hr := room hN
  unfold N at hr
  have hd := dualDen_le A₀ b X hs
  have hden : |(dualDen A₀ X : ℤ)| ≤ (2 : ℤ) ^ N := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast hd
  have hy : |if i = j then ((y 0).val : ℤ) else 0| ≤ (2 : ℤ) ^ N := by
    split
    · exact integer_bound ((Nat.le_of_lt_succ (y 0).isLt).trans hnN)
    · rw [abs_zero]; positivity
  have hc := (clear_size hN hd _ (h₀ i j)).2.2.2
  have hs' := dot_bound A₀ b X hn hm y i j S
  have hu := add_bound (hc.trans (pow_le_pow_right₀ (by decide)
    (show N + N ≤ 4 * N by omega))) hs'
  exact ⟨fit_small (mul_bound hden hy) (by omega), fit_small hc (by omega),
    fit_small hs' (by omega), fit_small hu (by omega), matrixAt_size A₀ b X hn hm y i j,
    fun l => fit_small (clear_size hN hd _ (hX l i j)).2.2.2 (by omega)⟩

variable {h : ℕ} (p : Preparation h)

/-- The two operands, product, old sum and new sum in each accumulation. -/
theorem accumulation_size (hn : 1 ≤ n) (hm : 1 ≤ m) (y : Point n m) (ys : List (Point n m))
    (hy : (y :: ys).Nodup) (u : Point n m) :
    let t := coeffBits (denseSize A₀ b X)
    let w := (weights y (layers y).toList).1 u
    let a := (prepare p A₀ b X ys).1 u
    let d := (matrixAt A₀ X y).det
    Fits t d ∧ Fits t w ∧ Fits t (d * w) ∧ Fits t a ∧ Fits t (d * w + a) := by
  obtain ⟨hnM,hmM⟩ := dims A₀ b X hn hm
  have hd : |(matrixAt A₀ X y).det| ≤ (2 : ℤ) ^ samplePower (denseSize A₀ b X) :=
    determinant_bound A₀ b X hn hm y
  have hw := (weights_spec y _ (layers y).nodup_toList).1
  rw [toList_toFinset] at hw
  have hu := buffer_bound hnM hmM y _ (Subset.refl _) u
  rw [← show (weights y (layers y).toList).1 u = cell y (layers y) (exponent u)
      from congrFun hw u] at hu
  refine ⟨fit_small hd le_rfl, fit_weight hu (by omega), fit_weight (mul_bound hd hu) le_rfl,
    ?_, ?_⟩
  · rw [(prepare_spec p A₀ b X ys (List.nodup_cons.mp hy).2).1]
    exact accumulate_size A₀ b X hn hm _ _
  · change Fits _ ((prepare p A₀ b X (y :: ys)).1 u)
    rw [(prepare_spec p A₀ b X _ hy).1]
    exact accumulate_size A₀ b X hn hm _ _

def ClearFits (t D : ℕ) (q : ℚ) :=
  Fits t q.num ∧ Fits t (q.den : ℤ) ∧ Fits t ((D / q.den : ℕ) : ℤ) ∧
    Fits t (dualInteger D q)

/-- A single certificate for all words at the length used by 'rate'. -/
structure Workspace (t : ℕ) : Prop where
  charge : rate p A₀ b X = p.elementary t
  addresses : ∀ k, k ≤ Fintype.card (Point n m) → Fits t (k : ℤ)
  factorials : ∀ k, k ≤ n → Fits t (k.factorial : ℤ)
  denominators : ∀ d, d ∣ dualDen A₀ X → Fits t (d : ℤ)
  fixed : ∀ i j, ClearFits t (dualDen A₀ X) (A₀ i j)
  varying : ∀ l i j, ClearFits t (dualDen A₀ X) (X l i j)
  entries : ∀ y i j S, MatrixFits A₀ X t y i j S
  layersFit : ∀ (y : Point n m) (l : Layer n m) (ls : List (Layer n m)),
    (l :: ls).Nodup → (l :: ls).toFinset ⊆ layers y →
      ((y l.1).val - l.2.val : ℤ) ≠ 0 ∧
        ∀ u, UpdateFits t y l (weights y ls).1 u
  contributions : ∀ (y : Point n m) (ys : List (Point n m)), (y :: ys).Nodup →
    ∀ u, let w := (weights y (layers y).toList).1 u
         let a := (prepare p A₀ b X ys).1 u
         let d := (matrixAt A₀ X y).det
         Fits t d ∧ Fits t w ∧ Fits t (d * w) ∧ Fits t a ∧ Fits t (d * w + a)

theorem workspace (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Workspace A₀ b X p (coeffBits (denseSize A₀ b X)) := by
  have hs : gridSize A₀ b X 0 ≤ denseSize A₀ b X := by simp [gridSize]
  obtain ⟨hnN,hmN,_,h₀,hX,_⟩ := gridSize_bounds A₀ b X hn hm hs
  have hN := hn.trans hnN
  have hc (q : ℚ) (hq : BoundedRational (denseSize A₀ b X) (q : ℝ)) :
      ClearFits (coeffBits (denseSize A₀ b X)) (dualDen A₀ X) q := by
    obtain ⟨a,b,c,d⟩ := clear_size hN (dualDen_le A₀ b X hs) q hq
    exact ⟨a,b,c,fit_small d (by have := room hN; omega)⟩
  refine ⟨rfl, address_size hnN hmN, fun k hk => factorial_size hN (hk.trans hnN),
    denominator_size A₀ b X hn hm, fun i j => hc _ (h₀ i j), fun l i j => hc _ (hX l i j),
    matrix_size A₀ b X hn hm, ?_, accumulation_size A₀ b X p hn hm⟩
  intro y l ls hl hls
  refine ⟨?_, update_size hN hnN hmN y l ls hl hls⟩
  have hm' : l ∈ layers y := hls (by simp)
  have hne := (mem_erase.mp (mem_sigma.mp hm').2).1
  exact sub_ne_zero.mpr (by exact_mod_cast mt Fin.ext hne.symm)

end SmoothedSDP.QE
