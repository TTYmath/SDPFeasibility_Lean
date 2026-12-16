import SmoothedSDP.FromContacts

/-!
# Input bounds for the normalized contact argument

A common upper bound H controls the dimensions and operator norms.
A nonzero primal right-hand side entry or a negative dual eigenvalue
must have magnitude at least 1/H. The exact precision and radii in the
paper have enough room for these bounds with H = 2^((N+2)^5).
-/

noncomputable section
namespace SmoothedSDP
open Sign Contact Lattice Matrix Finset

variable {n m N ℓ : ℕ}

/-- A polynomial bit budget for operator norms and reciprocal gaps. -/
def inputBudget (N : ℕ) : ℝ := (2 : ℝ) ^ ((N + 2) ^ 5 : ℕ)

theorem inputBudget_ge (N : ℕ) : 2 ≤ inputBudget N :=
  le_self_pow₀ (by norm_num) (by positivity)

theorem contactScale_pow (N : ℕ) : contactScale N ^ 100 = precisionBase N := by
  unfold contactScale
  rw [← Real.rpow_mul_natCast (zero_le_one.trans (precisionBase_gt_one N).le),
    show (1 / 100 : ℝ) * ((100 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

theorem precision_eq_radius (n N : ℕ) :
    precision n N = (contactRadius n N ^ 100)⁻¹ := by
  change (precisionBase N ^ (100 * n ^ 160 : ℕ))⁻¹ = ((precisionBase N ^ (n ^ 160)) ^ 100)⁻¹
  rw [← pow_mul, Nat.mul_comm _ 100]

theorem inputBudget_scale (N : ℕ) : 4 * inputBudget N ^ 3 ≤ contactScale N := by
  have hd : 500 ≤ (N + 2) ^ 95 :=
    (show 500 ≤ 2 ^ 95 by decide).trans (Nat.pow_le_pow_left (by omega) _)
  have he : (N + 2) ^ 5 * 5 * 100 ≤ (N + 2) ^ 100 := by
    rw [Nat.mul_assoc, show (N + 2) ^ 100 = (N + 2) ^ 5 * (N + 2) ^ 95 from
      pow_add _ 5 95]
    exact Nat.mul_le_mul_left _ hd
  have hH := inputBudget_ge N
  have hs : 0 ≤ contactScale N :=
    Real.rpow_nonneg (zero_le_one.trans (precisionBase_gt_one N).le) _
  calc
    _ ≤ inputBudget N ^ 2 * inputBudget N ^ 3 := by
      exact mul_le_mul_of_nonneg_right
        ((show (4 : ℝ) ≤ 2 ^ 2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hH _))
        (pow_nonneg (zero_le_two.trans hH) _)
    _ = inputBudget N ^ 5 := (pow_add _ 2 3).symm
    _ ≤ _ := by
      rw [← pow_le_pow_iff_left₀ (by positivity) hs (by decide : (100 : ℕ) ≠ 0),
        contactScale_pow, inputBudget, precisionBase, ← pow_mul, ← pow_mul]
      rw [Nat.mul_assoc] at he
      exact pow_le_pow_right₀ (by norm_num) he

theorem contactRadius_room (hn : 1 ≤ n) (N : ℕ) :
    contactScale N ^ 4 ≤ contactRadius n N := by
  have h := precisionBase_gt_one N
  have hs : 1 ≤ contactScale N := Real.one_le_rpow h.le (by norm_num)
  calc
    _ ≤ contactScale N ^ 100 := pow_le_pow_right₀ hs (by decide)
    _ = precisionBase N := contactScale_pow N
    _ ≤ _ := le_self_pow₀ h.le (by positivity : n ^ 160 ≠ 0)

/-- A scalar version of the two side inequalities. No upper bound on
the nonzero right-hand side entry is necessary. -/
private theorem contact_gap {H s ε a : ℝ} (hH : 2 ≤ H) (hs : 4 * H ^ 3 ≤ s)
    (he : s * ε ≤ 1) (ha : H⁻¹ ≤ a) :
    ε < a ∧ H * (a + H) ≤ s * (a - ε) ∧ H ^ 2 ≤ s * (a - ε) := by
  have hH₀ : 0 < H := by linarith
  have ha₀ : 0 < a := (inv_pos.mpr hH₀).trans_le ha
  have hs₀ : 0 < s := (by positivity : 0 < 4 * H ^ 3).trans_le hs
  have h₁ : 1 ≤ H * a := by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ hH₀).mp ha
  have h₂ : H ^ 2 ≤ H ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  have h₃ : H ≤ H ^ 2 := le_self_pow₀ (by linarith) (by decide)
  have h₄ : 4 * H ^ 2 ≤ s * a := by
    calc
      _ ≤ 4 * H ^ 2 * (H * a) := le_mul_of_one_le_right (by positivity) h₁
      _ = 4 * H ^ 3 * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs ha₀.le
  have h₅ := mul_le_mul_of_nonneg_right (by linarith : 2 * H ≤ s) ha₀.le
  refine ⟨lt_of_mul_lt_mul_left ?_ hs₀.le, ?_, ?_⟩ <;> linarith

private theorem contact_matrices {H s ε a t d : ℝ} (hH : 2 ≤ H) (hs : 4 * H ^ 3 ≤ s)
    (he : s * ε ≤ 1) (ha : a ≤ H) (ht : t ≤ H ^ 2) (hd : d ≤ H) (hd₀ : 0 ≤ d) :
    (s * a + t + s * ε) * d ≤ s ^ 4 := by
  have hH' : H ≤ H ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have hHs : H ≤ s := by linarith
  have hs' : 3 ≤ s := by linarith
  have hs₀ : 0 ≤ s := by linarith
  calc
    _ ≤ (s * s + s ^ 2 + 1) * s :=
      mul_le_mul (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (ha.trans hHs) hs₀)
        (ht.trans (pow_le_pow_left₀ (by linarith) hHs _))) he) (hd.trans hHs) hd₀ (by positivity)
    _ ≤ (3 * s ^ 2) * s := mul_le_mul_of_nonneg_right (by nlinarith) hs₀
    _ ≤ (s * s ^ 2) * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (sq_nonneg s)) hs₀
    _ = _ := by ring

private theorem contact_room {H s r : ℝ} (hH : 2 ≤ H)
    (hs : 4 * H ^ 3 ≤ s) (hr : s ^ 4 ≤ r) :
    H ≤ s ∧ 1 ≤ s ∧ s ≤ r ∧ 2 ≤ r ∧ s * (r ^ 100)⁻¹ ≤ 1 := by
  have hH' : H ≤ H ^ 3 := le_self_pow₀ (by linarith) (by decide)
  have hHs : H ≤ s := by linarith
  have hs' : 1 ≤ s := by linarith
  have hsr : s ≤ r := (le_self_pow₀ hs' (by decide : (4 : ℕ) ≠ 0)).trans hr
  have hr₀ : 1 ≤ r := hs'.trans hsr
  refine ⟨hHs, hs', hsr, by linarith, ?_⟩
  rw [← div_eq_mul_inv, div_le_one (by positivity)]
  exact hsr.trans (le_self_pow₀ hr₀ (by decide))

theorem inputBudget_dim (h : n ≤ N) : (n : ℝ) ≤ inputBudget N := by
  have he : N ≤ (N + 2) ^ 5 := Nat.le_trans (by omega : N ≤ N + 2)
    (Nat.le_self_pow (by decide) _)
  have h' : (n : ℝ) ≤ 2 ^ N := by exact_mod_cast h.trans Nat.lt_two_pow_self.le
  exact h'.trans (pow_le_pow_right₀ (by norm_num) he)

variable [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)

/-- The bad grid is a subset of the whole grid. We impose the operator
bounds on the whole grid, independently of any chosen contact. -/
theorem ContactData.of_bounds (dual : Bool)
    (hn : n ≤ N) (hm : m ≤ N)
    (hB : opBound h₀ ≤ inputBudget N)
    (hU : ∀ (U : Perturbation n m ℓ) i, opBound (symmetric hA U i) ≤ inputBudget N)
    (hp : dual = false → ∃ i, (inputBudget N)⁻¹ ≤ |b i|)
    (hd : dual = true → (inputBudget N)⁻¹ ≤ -leastEig h₀) :
    ContactData hA h₀ b dual N ℓ := by
  have hH := inputBudget_ge N
  have hs := inputBudget_scale N
  have hr := contactRadius_room (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) N
  obtain ⟨hHs, hs₁, hsr, hr₂, he⟩ := contact_room hH hs hr
  rw [← precision_eq_radius] at he
  have hdim : (Fintype.card (Fin n) : ℝ) ≤ inputBudget N := by
    rw [Fintype.card_fin]
    exact inputBudget_dim hn
  have ht (U : Perturbation n m ℓ) :
      (∑ i, opBound (symmetric hA U i)) ≤ inputBudget N ^ 2 := by
    calc
      _ ≤ ∑ _ : Fin m, inputBudget N := sum_le_sum (fun i _ => hU U i)
      _ = (m : ℝ) * inputBudget N := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
      _ ≤ _ := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (inputBudget_dim hm) (zero_le_two.trans hH)
  refine ⟨⟨hr₂, hs₁, hdim.trans hHs, hsr, (precision_pos n N).le,
    (precision_eq_radius n N).le, ?_⟩, ?_, ?_⟩
  · exact fun U => (contact_matrices hH hs he hB (ht U.val) hdim (by positivity)).trans hr
  · intro h
    obtain ⟨i, hi⟩ := hp h
    obtain ⟨hgap, hmul, _⟩ := contact_gap hH hs he hi
    refine ⟨i, hgap, fun U => le_trans ?_ hmul⟩
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hU U.val i) _) (by positivity) |>.trans
      (mul_le_mul_of_nonneg_right hdim (add_nonneg (abs_nonneg _) (zero_le_two.trans hH)))
  · intro h
    obtain ⟨hgap, _, hmul⟩ := contact_gap hH hs he (hd h)
    exact ⟨hgap, fun U => (ht U.val).trans hmul⟩

/-- Use the largest coordinate of an eigenvector to bound each eigenvalue. -/
theorem opBound_entries {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    {D : ℝ} (hD : ∀ i j, |M i j| ≤ D) : opBound hM ≤ (n : ℝ) * D := by
  apply Finset.sup'_le
  intro i _
  let x : Fin n → ℝ := ⇑(hM.eigenvectorBasis i)
  have hx : x ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun j => |x j|) univ_nonempty
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  have hj₀ : 0 < |x j| := (abs_pos.mpr hk).trans_le (hj k (mem_univ _))
  have he : (M *ᵥ x) j = hM.eigenvalues i * x j :=
    congrFun (hM.mulVec_eigenvectorBasis i) j
  apply le_of_mul_le_mul_right _ hj₀
  rw [← abs_mul, ← he]
  change |∑ l, M j l * x l| ≤ _
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, D * |x j| := by
      refine sum_le_sum fun l _ => ?_
      rw [abs_mul]
      exact mul_le_mul (hD j l) (hj l (mem_univ _)) (abs_nonneg _)
        ((abs_nonneg _).trans (hD j l))
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, mul_assoc]

omit [NeZero n] in
theorem inputBudget_matrix (hn : n ≤ N) :
    (n : ℝ) * (2 ^ N + 2 ^ N) ≤ inputBudget N := by
  have hn' : (n : ℝ) ≤ 2 ^ N := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
  have he : N + (N + 1) ≤ (N + 2) ^ 5 := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < N + 2) (by decide : 2 ≤ 5))
    nlinarith
  calc
    _ ≤ 2 ^ N * ((2 : ℝ) ^ N + 2 ^ N) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    _ = (2 : ℝ) ^ (N + (N + 1)) := by rw [pow_add, pow_succ]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) he

/-- Fixed entry bounds and the bit length of the grid suffice for all
the matrix estimates, uniformly over the perturbations. -/
theorem ContactData.of_entries (dual : Bool) (hn : n ≤ N) (hm : m ≤ N) (hℓ : ℓ ≤ N)
    (hB : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hfixed : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N)
    (hp : dual = false → ∃ i, (inputBudget N)⁻¹ ≤ |b i|)
    (hd : dual = true → (inputBudget N)⁻¹ ≤ -leastEig h₀) :
    ContactData hA h₀ b dual N ℓ := by
  apply ContactData.of_bounds hA h₀ b dual hn hm _ _ hp hd
  · refine le_trans (opBound_entries h₀ ?_) (inputBudget_matrix hn)
    exact fun i j => (hB i j).trans (le_add_of_nonneg_right (by positivity))
  · intro U i
    refine le_trans (opBound_entries (symmetric hA U i) ?_) (inputBudget_matrix hn)
    intro j k
    have hu : (U i s(j,k)).val ≤ 2 ^ N :=
      (U i s(j,k)).isLt.le.trans (Nat.pow_le_pow_right (by decide) hℓ)
    change |A i j k + ((U i s(j,k)).val : ℝ)| ≤ _
    refine (abs_add_le _ _).trans (add_le_add (hfixed i j k) ?_)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hu

/-- A common denominator up to 2^((N+2)^3) leaves room for the product
bound over the nonzero eigenvalues of the scaled integer matrix. -/
theorem dualGap_of_denominator (hn : n ≤ N) (hB : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hneg : ¬ A₀.PosSemidef) {D : ℝ} (hd : 0 < D) (hd' : D ≤ (2 : ℝ) ^ ((N + 2) ^ 3))
    (hint : ∀ i j, ∃ z : ℤ, D * A₀ i j = (z : ℝ)) :
    (inputBudget N)⁻¹ ≤ -leastEig h₀ := by
  let L := (2 : ℝ) ^ ((N + 2) ^ 3)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hL' : 2 ^ N ≤ L := pow_le_pow_right₀ (by norm_num)
    ((by omega : N ≤ N + 2).trans (Nat.le_self_pow (by decide) _))
  have hn' : (n : ℝ) ≤ L :=
    (show (n : ℝ) ≤ 2 ^ N by exact_mod_cast hn.trans Nat.lt_two_pow_self.le).trans hL'
  have hD : (D • A₀).IsHermitian := h₀.smul (star_trivial D)
  have hscaled : opBound hD ≤ L ^ 3 := by
    refine (opBound_entries hD (D := L * L) ?_).trans ?_
    · intro i j
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hd]
      exact mul_le_mul hd' ((hB i j).trans hL') (abs_nonneg _) (zero_le_one.trans hL)
    · exact (mul_le_mul_of_nonneg_right hn' (by positivity : 0 ≤ L * L)).trans_eq (by ring)
  have hlarge := one_le_pow₀ (n := 3) hL
  have hgap := Spectral.dual_gap h₀ hneg hd hD hint hlarge
    (fun i => (le_sup' (fun j => |hD.eigenvalues j|) (mem_univ i)).trans hscaled)
  rw [Fintype.card_fin] at hgap
  have hprod : D * (L ^ 3) ^ (n - 1) ≤ inputBudget N := by
    have hn₀ : 0 < n := NeZero.pos _
    calc
      _ ≤ L ^ 3 * (L ^ 3) ^ (n - 1) :=
        mul_le_mul_of_nonneg_right (hd'.trans (le_self_pow₀ hL (by decide))) (by positivity)
      _ = (L ^ 3) ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn₀]
      _ ≤ _ := by
        have he : (N + 2) ^ 3 * (3 * n) ≤ (N + 2) ^ 5 := by
          rw [show (N + 2) ^ 5 = (N + 2) ^ 3 * (N + 2) ^ 2 from pow_add _ 3 2]
          exact Nat.mul_le_mul_left _ (by nlinarith)
        unfold L inputBudget
        rw [← pow_mul _ 3, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) he
  rw [← one_div]
  exact (one_div_le_one_div_of_le (by positivity) hprod).trans hgap

/-- Use a nonzero rational entry on the primal side or an indefinite
or negative semidefinite rational matrix on the dual side. The two
denominators need only be supplied in the corresponding branch. -/
theorem ContactData.of_denominators (dual : Bool) (hn : n ≤ N) (hm : m ≤ N) (hℓ : ℓ ≤ N)
    (hB : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hfixed : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N)
    (hp : dual = false → ∃ (i : Fin m) (D : ℝ) (z : ℤ), 0 < D ∧ D ≤ (2 : ℝ) ^ N ∧
      z ≠ 0 ∧ D * b i = (z : ℝ))
    (hd : dual = true → ¬ A₀.PosSemidef ∧ ∃ D : ℝ, 0 < D ∧
      D ≤ (2 : ℝ) ^ ((N + 2) ^ 3) ∧ ∀ i j, ∃ z : ℤ, D * A₀ i j = (z : ℝ)) :
    ContactData hA h₀ b dual N ℓ := by
  refine ContactData.of_entries hA h₀ b dual hn hm hℓ hB hfixed ?_ ?_
  · intro h
    obtain ⟨i, D, z, hd₀, hd', hz, heq⟩ := hp h
    have hD : D ≤ inputBudget N := hd'.trans
      (pow_le_pow_right₀ (by norm_num)
        ((by omega : N ≤ N + 2).trans (Nat.le_self_pow (by decide) _)))
    refine ⟨i, ?_⟩
    rw [← one_div]
    refine (one_div_le_one_div_of_le hd₀ hD).trans ?_
    rw [div_le_iff₀ hd₀, mul_comm, ← abs_of_pos hd₀, ← abs_mul, heq]
    exact_mod_cast Int.one_le_abs hz
  · intro h
    obtain ⟨hneg, D, hd₀, hd', hint⟩ := hd h
    exact dualGap_of_denominator h₀ hn hB hneg hd₀ hd' hint

end SmoothedSDP
