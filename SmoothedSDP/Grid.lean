import SmoothedSDP.Reduction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fixed-pair small ball bound

In the notation of `SmoothedSDPFeasibility.tex`, this proves (fixed-pair)
by counting assignments on the product grid. The point of using `Sym2`
is that an off-diagonal entry and its transpose share one random variable.
All centers are allowed to be real. The condition `Y j j = 1` is enough:
positivity of Y and the other diagonal bounds are unnecessary here.
-/

noncomputable section
namespace SmoothedSDP.Grid

/-- Probability by counting in a uniform finite sample space. -/
def prob {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  (Nat.card {x // P x} : ℝ) / Fintype.card Ω

/-- Both finite probability conventions agree. -/
theorem prob_eq_finset {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    prob P = SmoothedSDP.prob (Finset.univ.filter P) := by
  simp only [prob, SmoothedSDP.prob, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prob_mono {Ω : Type} [Fintype Ω] {P Q : Ω → Prop} (h : ∀ x, P x → Q x) :
    prob P ≤ prob Q := by
  classical
  unfold prob
  simp only [Nat.card_eq_fintype_card]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Fintype.card_subtype_mono P Q h))
    (by positivity)

variable {I K : Type} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]
variable {n m W : ℕ}

/-- Erasing the same coordinate in each row is injective on this event.
Replacing those erased coordinates by arbitrary new entries then injects
the event times the fresh entries into the original product grid. -/
theorem count_of_unique (k : K) (P : (I → K → Fin W) → Prop)
    (h : ∀ U V, P U → P V → (∀ i j, j ≠ k → U i j = V i j) → U = V) :
    Nat.card {U // P U} * W ^ Fintype.card I ≤ Fintype.card (I → K → Fin W) := by
  classical
  let f : {U // P U} × (I → Fin W) → (I → K → Fin W) :=
    fun p i j => if j = k then p.2 i else p.1.val i j
  have hinj : Function.Injective f := by
    intro p q heq
    apply Prod.ext
    · apply Subtype.ext
      apply h _ _ p.1.property q.1.property
      intro i j hj
      simpa [f, hj] using congrFun (congrFun heq i) j
    · funext i
      simpa [f] using congrFun (congrFun heq i) k
  simpa only [Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Uniform product-grid probability version of `count_of_unique`. -/
theorem prob_of_unique (hW : 0 < W) (k : K) (P : (I → K → Fin W) → Prop)
    (h : ∀ U V, P U → P V → (∀ i j, j ≠ k → U i j = V i j) → U = V) :
    prob P ≤ 1 / (W : ℝ) ^ Fintype.card I := by
  have hΩ : 0 < Fintype.card (I → K → Fin W) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    positivity
  unfold prob
  rw [div_le_div_iff₀ (by exact_mod_cast hΩ) (by positivity), one_mul]
  exact_mod_cast count_of_unique k P h

/-- A difference of distinct grid values has absolute value at least one. -/
lemma unit_gap {a b : Fin W} (h : a ≠ b) :
    1 ≤ |(a.val : ℝ) - b.val| := by
  rcases lt_or_gt_of_ne (mt Fin.ext h) with hab | hab
  · have h' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [neg_le_abs ((a.val : ℝ) - b.val)]
  · have h' : (b.val : ℝ) + 1 ≤ a.val := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [le_abs_self ((a.val : ℝ) - b.val)]

/-- The independent upper triangular entries of the m matrices, including the diagonal. -/
abbrev Sample (n m W : ℕ) := Fin m → Sym2 (Fin n) → Fin W

theorem sample_card (n m W : ℕ) :
    Fintype.card (Sample n m W) = W ^ (m * (n * (n + 1) / 2)) := by
  simp only [Sample, Fintype.card_fun, Fintype.card_fin, Sym2.card,
    Nat.choose_two_right, Nat.add_sub_cancel, ← pow_mul]
  rw [Nat.mul_comm (n + 1) n, Nat.mul_comm _ m]

/-- Turn a single row of independent entries into a symmetric real matrix. -/
def noise (U : Sym2 (Fin n) → Fin W) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => ((U s(a, b)).val : ℝ)

theorem noise_symm (U : Sym2 (Fin n) → Fin W) : (noise U).IsSymm := by
  ext i j
  simp only [noise, Matrix.transpose_apply, Matrix.of_apply, Sym2.eq_swap (a := j) (b := i)]

/-- A change in one diagonal variable gives exactly a matrix unit. -/
lemma noise_sub (j : Fin n) (U V : Sym2 (Fin n) → Fin W)
    (h : ∀ k, k ≠ s(j, j) → U k = V k) :
    noise U - noise V =
      Matrix.single j j (((U s(j, j)).val : ℝ) - (V s(j, j)).val) := by
  ext a b
  by_cases hab : j = a ∧ j = b
  · rcases hab with ⟨rfl, rfl⟩
    simp [noise]
  · have hne : s(a,b) ≠ s(j,j) := by
      intro hdiag
      rcases Sym2.eq_iff.mp hdiag with h | h <;> exact hab ⟨h.1.symm, h.2.symm⟩
    simp [noise, hab, h _ hne]

/-- Euclidean residual of the m trace equations at a fixed pair (Y,u). -/
def residual (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (b : Fin m → ℝ)
    (U : Sample n m W) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i => ((A i + noise (U i)) * Y).trace - u * b i

/-- Equation (fixed-pair). The hypothesis on the length is strict, so even
the endpoints of a closed interval cannot hold two distinct grid points. -/
theorem fixed_pair (hW : 0 < W) {δ : ℝ} (hδ : 2 * δ < 1)
    (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (Y : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (b : Fin m → ℝ)
    (j : Fin n) (hj : Y j j = 1) :
    prob (fun U : Sample n m W => ‖residual A Y u b U‖ ≤ δ) ≤ 1 / (W : ℝ) ^ m := by
  apply le_trans (prob_of_unique hW s(j,j) _ ?_)
  · simp
  intro U V hU hV hrest
  funext i k
  by_cases hk : k = s(j,j)
  · subst k
    have hdiff : residual A Y u b U i - residual A Y u b V i =
        ((U i s(j,j)).val : ℝ) - (V i s(j,j)).val := by
      simp only [residual, WithLp.ofLp_toLp, sub_sub_sub_cancel_right]
      rw [← Matrix.trace_sub, ← Matrix.sub_mul, add_sub_add_left_eq_sub,
        noise_sub j _ _ (hrest i), Matrix.trace_single_mul, hj, smul_eq_mul, mul_one]
    by_contra hne
    have hgap := unit_gap hne
    rw [← hdiff] at hgap
    have h₁ := (PiLp.norm_apply_le (residual A Y u b U) i).trans hU
    have h₂ := (PiLp.norm_apply_le (residual A Y u b V) i).trans hV
    rw [Real.norm_eq_abs] at h₁ h₂
    linarith [abs_sub (residual A Y u b U i) (residual A Y u b V i)]
  · exact hrest i k hk

/-! ## A coordinate bound for short intervals -/

omit [DecidableEq K] in
/-- A coordinate with a large enough coefficient exists by the Euclidean
norm estimate. This gives an elementary bound, independent of the profile
`F_v`. -/
lemma exists_large_coordinate (v : EuclideanSpace ℝ K) {δ : ℝ}
    (hv : 1 ≤ ‖v‖) (hδ : (Fintype.card K : ℝ) * (2 * δ) ^ 2 < 1) :
    ∃ k, 2 * δ < |v k| := by
  by_contra! h
  have hsq : ‖v‖ ^ 2 ≤ (Fintype.card K : ℝ) * (2 * δ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : K, (2 * δ) ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
      _ = _ := by simp
  nlinarith

/-- A translated product of rows of width W. For each row, one sufficiently
large coefficient gives a factor 1/W. The targets and translations are
fixed before drawing the rows. This does not use the stronger lattice
estimate (interval) in the manuscript. -/
theorem short_intervals (hW : 0 < W) (v : EuclideanSpace ℝ K)
    {δ : ℝ} (hv : 1 ≤ ‖v‖) (hδ : (Fintype.card K : ℝ) * (2 * δ) ^ 2 < 1)
    (q : I → K → ℝ) (z : I → ℝ) :
    prob (fun U : I → K → Fin W =>
      ∀ i, |(∑ j, (q i j + (U i j).val) * v j) - z i| ≤ δ) ≤
      1 / (W : ℝ) ^ Fintype.card I := by
  obtain ⟨k, hk⟩ := exists_large_coordinate v hv hδ
  apply prob_of_unique hW k
  intro U V hU hV hrest
  funext i j
  by_cases hj : j = k
  · subst j
    by_contra hne
    let x := (∑ l, (q i l + (U i l).val) * v l) - z i
    let y := (∑ l, (q i l + (V i l).val) * v l) - z i
    have hdiff : x - y = (((U i k).val : ℝ) - (V i k).val) * v k := by
      dsimp [x, y]
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · rw [← sub_mul, add_sub_add_left_eq_sub]
      · intro l _ hl
        rw [hrest i l hl, sub_self]
      · simp
    have hle : |x - y| ≤ 2 * δ := by
      have hx : |x| ≤ δ := hU i
      have hy : |y| ≤ δ := hV i
      linarith [abs_sub x y]
    rw [hdiff, abs_mul] at hle
    have hmul := mul_le_mul_of_nonneg_right (unit_gap hne) (abs_nonneg (v k))
    exact (not_le.mpr hk) (by simpa only [one_mul] using hmul.trans hle)
  · exact hrest i j hj

/-! ## Two tests on independent sources of randomness -/

variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

/-- Equation (conditional-tests), for any uniform upper bound r on all
second-test probabilities. No independence between the test *outcomes*
is required. -/
theorem conditional_tests [Nonempty Ω] [Nonempty Ψ] (A : Ω → Prop)
    (B : Ω → Ψ → Prop) (r : ℝ) (hB : ∀ v, prob (B v) ≤ r) :
    prob (fun w : Ω × Ψ => A w.1 ∧ B w.1 w.2) ≤ prob A * r := by
  classical
  have hΩ : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hΨ : (0 : ℝ) < Fintype.card Ψ := by exact_mod_cast Fintype.card_pos
  unfold prob at *
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_prod, Nat.cast_mul,
    ← Finset.sum_boole] at hB ⊢
  rw [div_le_iff₀ (by positivity), Fintype.sum_prod_type, div_mul_eq_mul_div,
    ← mul_assoc, div_mul_cancel₀ _ hΩ.ne', Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro v _
  by_cases h : A v
  · simpa [h] using (div_le_iff₀ hΨ).mp (hB v)
  · simp [h]

/-! ## Uniform comparison with a shifted and enlarged grid -/

/-- Bernoulli's inequality gives an explicit sufficient condition for the
enlargement of a grid of dimension D to cost at most a factor of two. -/
theorem enlargement_factor {D L : ℕ} (hW : 0 < W) (hsize : 4 * D * L ≤ W) :
    (W + 2 * L) ^ D ≤ 2 * W ^ D := by
  have hsize' : 4 * (D : ℝ) * L ≤ W := by exact_mod_cast hsize
  have hden : 0 < (W : ℝ) + 2 * L := by positivity
  have hbase : -2 ≤ -(2 * (L : ℝ)) / ((W : ℝ) + 2 * L) := by
    rw [le_div_iff₀ hden]
    linarith [Nat.cast_nonneg (α := ℝ) W, Nat.cast_nonneg (α := ℝ) L]
  have hratio : (1 : ℝ) / 2 ≤ ((W : ℝ) / (W + 2 * (L : ℝ))) ^ D := by
    rw [show (W : ℝ) / (W + 2 * (L : ℝ)) =
        1 + -(2 * (L : ℝ)) / ((W : ℝ) + 2 * L) by field_simp; ring]
    refine le_trans ?_ (one_add_mul_le_pow hbase D)
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hden]
    linarith [Nat.cast_nonneg (α := ℝ) L]
  rw [div_pow, div_le_div_iff₀ (by norm_num) (pow_pos hden D), one_mul, mul_comm _ 2] at hratio
  exact_mod_cast hratio

/-- Comparison by injecting the original event, with the independent second
draw retained, into the event on a larger product space. -/
theorem prob_comparison {Θ : Type} [Fintype Θ] [Nonempty Θ] [Nonempty Ω] [Nonempty Ψ]
    (A : Ω → Prop) (B : Ψ × Θ → Prop) (f : Ω → Θ → Ψ)
    (hf : ∀ t, Function.Injective (fun x => f x t))
    (hAB : ∀ x t, A x → B (f x t, t)) (hsize : Fintype.card Ψ ≤ 2 * Fintype.card Ω) :
    prob A ≤ 2 * prob B := by
  classical
  let g : {x // A x} × Θ → {w // B w} :=
    fun p => ⟨(f p.1.val p.2, p.2), hAB _ _ p.1.property⟩
  have hg : Function.Injective g := by
    rintro ⟨x, t⟩ ⟨y, u⟩ h
    have heq : (f x.val t, t) = (f y.val u, u) := congrArg Subtype.val h
    obtain ⟨h₁, rfl⟩ := Prod.mk.inj heq
    exact Prod.ext (Subtype.ext (hf _ h₁)) rfl
  have hc : Nat.card {x // A x} * Fintype.card Θ ≤ Nat.card {w // B w} := by
    simpa only [Fintype.card_prod, Nat.card_eq_fintype_card]
      using Fintype.card_le_of_injective g hg
  unfold prob
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), Fintype.card_prod]
  exact_mod_cast (show Nat.card {x // A x} * (Fintype.card Ψ * Fintype.card Θ) ≤
      2 * Nat.card {w // B w} * Fintype.card Ω by
    rw [mul_comm (Fintype.card Ψ), ← mul_assoc, mul_comm 2, mul_assoc _ 2 (Fintype.card Ω)]
    exact Nat.mul_le_mul hc hsize)

/-- Draw V on [-L,W-1+L] and add the integer shift determined by the
independent draw t. -/
def shifted {L : ℕ} (shift : Ψ → I → ℤ)
    (w : (I → Fin (W + 2 * L)) × Ψ) (i : I) : ℤ :=
  ((w.1 i).val : ℤ) - L + shift w.2 i

/-- Equation (grid-comparison), for any integer shift bounded by L in
each coordinate. The index type I may be `Fin m × Sym2 (Fin n)` so that
the dimension here is exactly md. -/
theorem grid_comparison [Nonempty Ψ] {L : ℕ} (hW : 0 < W)
    (hsize : 4 * Fintype.card I * L ≤ W) (shift : Ψ → I → ℤ)
    (hshift : ∀ t i, |shift t i| ≤ (L : ℤ)) (P : (I → ℤ) → Prop) :
    prob (fun U : I → Fin W => P (fun i => ((U i).val : ℤ))) ≤
      2 * prob (fun w : (I → Fin (W + 2 * L)) × Ψ =>
        P (shifted (W := W) (L := L) shift w)) := by
  haveI : NeZero W := ⟨hW.ne'⟩
  haveI : NeZero (W + 2 * L) := ⟨by omega⟩
  let f : (I → Fin W) → Ψ → (I → Fin (W + 2 * L)) :=
    fun U t i => ⟨(((U i).val : ℤ) + L - shift t i).toNat, by
      have := abs_le.mp (hshift t i)
      have := (U i).isLt
      omega⟩
  have hback (U : I → Fin W) (t : Ψ) (i : I) :
      shifted (W := W) (L := L) shift (f U t, t) i = ((U i).val : ℤ) := by
    dsimp [shifted, f]
    have := abs_le.mp (hshift t i)
    omega
  refine prob_comparison _ _ f ?_ ?_ ?_
  · intro t U V heq
    change f U t = f V t at heq
    funext i
    apply Fin.ext
    have h := hback U t i
    rw [heq, hback] at h
    exact_mod_cast h.symm
  · intro U t hU
    rw [show shifted (W := W) (L := L) shift (f U t, t) =
        (fun i => ((U i).val : ℤ)) from funext (hback U t)]
    exact hU
  · simp only [Fintype.card_fun, Fintype.card_fin]
    exact enlargement_factor hW hsize

/-- In the manuscript D = md ≤ n^4, and the half-width of the added
border is the ceiling of the square root of W. Here n^14 suffices for
the grid-size comparison alone. -/
theorem grid_size_sufficient {D : ℕ} (hn : 2 ≤ n) (hD : D ≤ n ^ 4) (hW : n ^ 14 ≤ W) :
    4 * D * ⌈Real.sqrt W⌉₊ ≤ W := by
  have hlarge : (8 * D) ^ 2 ≤ W := by
    calc
      _ = 2 ^ 6 * D ^ 2 := by ring
      _ ≤ n ^ 6 * (n ^ 4) ^ 2 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left hn 6) (Nat.pow_le_pow_left hD 2)
      _ = n ^ 14 := by ring
      _ ≤ _ := hW
  have hnpos : 0 < n := by omega
  have hpos : 1 ≤ W := (show 0 < n ^ 14 by positivity).trans_le hW
  have hsq : 8 * (D : ℝ) ≤ Real.sqrt W :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast hlarge)
  have hceil : (⌈Real.sqrt W⌉₊ : ℝ) ≤ 2 * Real.sqrt W := by
    have hone : 1 ≤ Real.sqrt W := Real.one_le_sqrt.mpr (by exact_mod_cast hpos)
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (W : ℝ))]
  have hmul := mul_le_mul hsq hceil (by positivity) (by positivity)
  have hfinal : 4 * (D : ℝ) * ⌈Real.sqrt W⌉₊ ≤ (W : ℝ) := by
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) W)]
  exact_mod_cast hfinal

end SmoothedSDP.Grid
