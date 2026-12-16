import SmoothedSDP.Lemma8Kernel
import SmoothedSDP.RationalSpace
import SmoothedSDP.ContactDirections

/-!
# The two deterministic perturbations for a minimizing subspace

Choose integer columns spanning the kernel of the row matrix of a minimizer.
Every point of the subspace is orthogonal to these columns. Project onto the
subspace before introducing the second draw. For matrices the projection uses
trace coefficients, while the perturbation columns use ordinary upper triangles.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Matrix Finset Grid Sign

variable {n m p e d : ℕ} {W r : ℝ}

/-- The integer columns may be fixed once for the chosen rational subspace. -/
structure KernelBasis (W : ℝ) (Q : Matrix (Fin e) (Fin p) ℤ)
    (B : Matrix (Fin p) (Fin (p - e)) ℤ) : Prop where
  kernel : Q * B = 0
  short : ∀ k, (∑ i, (B i k : ℝ) ^ 2) ≤ (W ^ (8 / 100 : ℝ)) ^ 2
  expansive : ∀ u : Fin (p - e) → ℝ, (∑ k, (u k) ^ 2) ≤ ∑ i, (toReal B *ᵥ u) i ^ 2
  spans : ∀ x ∈ LinearMap.ker (toReal Q).toLin', ∃ u : Fin (p - e) → ℝ, toReal B *ᵥ u = x

theorem kernel_basis_of_minimizer {v : Fin p → ℝ} {Q : Matrix (Fin e) (Fin p) ℤ}
    (hn : 2 ≤ n) (hp : p ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ W) (hQ : Admissible Q v r)
    (ho : profile W v r = Real.logb W (height Q) + 3 / 100 * (e : ℝ)) :
    ∃ B, KernelBasis W Q B := by
  obtain ⟨B, hk, hs, he, hr⟩ := lemma8_kernel hn hp hW hQ ho
  exact ⟨B, hk, hs, he, hr⟩

theorem KernelBasis.orthogonal {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin p) (Fin (p - e)) ℤ} (hB : KernelBasis W Q B)
    {x : Fin p → ℝ} (hx : x ∈ realRowSpace Q) : (toReal B)ᵀ *ᵥ x = 0 := by
  obtain ⟨y, rfl⟩ := (mem_realRowSpace Q x).mp hx
  have hz : toReal Q * toReal B = 0 := by
    change Q.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 0
    rw [← Matrix.map_mul, hB.kernel, Matrix.map_zero _ (map_zero _)]
  rw [mulVec_mulVec, ← transpose_mul, hz, transpose_zero, zero_mulVec]

/-- Entry bound in the integer form used by the comparison of the split grids. -/
theorem KernelBasis.entry_le {Q : Matrix (Fin e) (Fin p) ℤ}
    {B : Matrix (Fin p) (Fin (p - e)) ℤ} (hB : KernelBasis W Q B) (hw : 0 ≤ W)
    (i : Fin p) (k : Fin (p - e)) : |B i k| ≤ (⌊W ^ (8 / 100 : ℝ)⌋₊ : ℤ) := by
  have hs := (single_le_sum (fun j _ => sq_nonneg (B j k : ℝ)) (mem_univ i)).trans (hB.short k)
  have ha : ((B i k).natAbs : ℝ) ≤ W ^ (8 / 100 : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hs⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast Nat.le_floor ha

/-- A minimizing point in the subspace, with the prescribed approximation error. -/
structure CoefficientProjection (Q : Matrix (Fin e) (Fin p) ℤ) (v v₀ : Fin p → ℝ)
    (r : ℝ) : Prop where
  mem : v₀ ∈ realRowSpace Q
  nearest : (∑ i, (v i - v₀ i) ^ 2) = coefficientDist v (realRowSpace Q) ^ 2
  error : (∑ i, (v i - v₀ i) ^ 2) ≤ r ^ 2

theorem Admissible.projection {Q : Matrix (Fin e) (Fin p) ℤ} {v : Fin p → ℝ}
    (hQ : Admissible Q v r) : ∃ v₀, CoefficientProjection Q v v₀ r := by
  let D := coefficientDist v (realRowSpace Q)
  have hD : 0 ≤ D := Metric.infDist_nonneg
  obtain ⟨v₀, hv₀, he⟩ := (coefficientDist_le_iff v (realRowSpace Q) hD).mp le_rfl
  have heq : D ^ 2 ≤ ∑ i, (v i - v₀ i) ^ 2 := by
    let a := ∑ i, (v i - v₀ i) ^ 2
    have ha : 0 ≤ a := sum_nonneg fun _ _ => sq_nonneg _
    have hd : D ≤ Real.sqrt a :=
      (coefficientDist_le_iff _ _ (Real.sqrt_nonneg a)).mpr
        ⟨v₀, hv₀, (Real.sq_sqrt ha).ge⟩
    exact (pow_le_pow_left₀ hD hd 2).trans_eq (Real.sq_sqrt ha)
  have hdist : D ≤ |r| := by
    obtain ⟨_, y, hy⟩ := admissible_iff.mp hQ
    apply (coefficientDist_le_iff _ _ (abs_nonneg r)).mpr
    exact ⟨_, ⟨y, rfl⟩, by rw [sq_abs]; exact hy⟩
  exact ⟨v₀, hv₀, le_antisymm he heq,
    he.trans ((pow_le_pow_left₀ hD hdist 2).trans_eq (sq_abs r))⟩

/-- The vector split identity holds on the entire chosen subspace. -/
theorem KernelBasis.pencil {Q : Matrix (Fin e) (Fin m) ℤ}
    {B : Matrix (Fin m) (Fin (m - e)) ℤ} (hB : KernelBasis W Q B)
    {x₀ : Fin m → ℝ} (hx : x₀ ∈ realRowSpace Q)
    (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Fin (m - e) → Matrix (Fin n) (Fin n) ℝ) :
    pencil (shiftRows V (toReal B) P) x₀ = pencil V x₀ :=
  split_pencil V _ P x₀ (hB.orthogonal hx)

/-- First row of (split), with its nearest point and the short integer kernel basis. -/
theorem kernel_split_x {Q : Matrix (Fin e) (Fin m) ℤ} {x : Fin m → ℝ}
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hW : (n : ℝ) ^ 400 ≤ W) (hQ : Admissible Q x r)
    (ho : profile W x r = Real.logb W (height Q) + 3 / 100 * (e : ℝ)) :
    ∃ B x₀, KernelBasis W Q B ∧ CoefficientProjection Q x x₀ r ∧
      (toReal B)ᵀ *ᵥ x₀ = 0 ∧
      ∀ (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Fin (m - e) → Matrix (Fin n) (Fin n) ℝ),
        pencil (shiftRows V (toReal B) P) x₀ = pencil V x₀ := by
  obtain ⟨B, hB⟩ := kernel_basis_of_minimizer hn hm hW hQ ho
  obtain ⟨x₀, hx⟩ := hQ.projection
  exact ⟨B, x₀, hB, hx, hB.orthogonal hx.mem, hB.pencil hx.mem⟩

/-- The ordering of symmetric coefficients used in `Contact.directions`. -/
abbrev triangleDim (n : ℕ) := Fintype.card (Sym2 (Fin n))

def matrixCoords (Y : Matrix (Fin n) (Fin n) ℝ) (i : Fin (triangleDim n)) : ℝ :=
  traceCoeff Y ((Fintype.equivFin _).symm i)

/-- The inverse of the coefficient map divides the off-diagonal entries by two. -/
def fromCoords (u : Fin (triangleDim n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i = j then u (Fintype.equivFin _ s(i,j))
    else u (Fintype.equivFin _ s(i,j)) / 2

theorem fromCoords_symm (u : Fin (triangleDim n) → ℝ) : (fromCoords u).IsSymm := by
  ext i j
  simp only [fromCoords, Matrix.transpose_apply, Matrix.of_apply, Sym2.eq_swap (a := j) (b := i)]
  by_cases h : i = j
  · subst j; rfl
  simp [h, Ne.symm h]

theorem matrixCoords_fromCoords (u : Fin (triangleDim n) → ℝ) :
    matrixCoords (fromCoords u) = u := by
  funext i
  obtain ⟨c, rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective i
  rw [matrixCoords, Equiv.symm_apply_apply]
  induction c using Sym2.ind with
  | _ a b =>
    rw [traceCoeff_apply (fromCoords_symm u)]
    by_cases h : a = b <;> simp [h, fromCoords]
    ring

/-- The ordinary Frobenius error is bounded by the coefficient error. -/
theorem matrixCoords_error {Y Y₀ : Matrix (Fin n) (Fin n) ℝ}
    (hY : Y.IsSymm) (hY₀ : Y₀.IsSymm) :
    (∑ i, ∑ j, (Y i j - Y₀ i j) ^ 2) ≤
      ∑ k, (matrixCoords Y k - matrixCoords Y₀ k) ^ 2 := by
  have hsub : traceCoeff (Y - Y₀) = traceCoeff Y - traceCoeff Y₀ := by
    funext c
    induction c using Sym2.ind with
    | _ a b =>
      rw [Pi.sub_apply, traceCoeff_apply (hY.sub hY₀), traceCoeff_apply hY, traceCoeff_apply hY₀,
        Matrix.sub_apply]
      split <;> ring
  refine (Contact.traceCoeff_sq (hY.sub hY₀)).1.trans_eq ?_
  rw [hsub]
  exact ((Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp
    (fun c => (traceCoeff Y c - traceCoeff Y₀ c) ^ 2)).symm

/-- The entries of each kernel column form an ordinary upper triangle. -/
def kernelMatrix (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (k : Fin d) :
    Matrix (Fin n) (Fin n) ℝ :=
  fromEntries fun c => (B (Fintype.equivFin _ c) k : ℝ)

theorem kernelMatrix_symm (B : Matrix (Fin (triangleDim n)) (Fin d) ℤ) (k : Fin d) :
    (kernelMatrix B k).IsSymm := fromEntries_symm _

theorem KernelBasis.trace_orthogonal {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
    {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ} (hB : KernelBasis W Q B)
    {Y₀ : Matrix (Fin n) (Fin n) ℝ} (hy : matrixCoords Y₀ ∈ realRowSpace Q)
    (k : Fin (triangleDim n - e)) : (kernelMatrix B k * Y₀).trace = 0 := by
  rw [kernelMatrix, trace_fromEntries, dotProduct,
    ← (Fintype.equivFin (Sym2 (Fin n))).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  exact congrFun (hB.orthogonal hy) k

/-- The matrix split identity holds on the entire chosen subspace. -/
theorem KernelBasis.constraints {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
    {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ} (hB : KernelBasis W Q B)
    {Y₀ : Matrix (Fin n) (Fin n) ℝ} (hy : matrixCoords Y₀ ∈ realRowSpace Q)
    (V : Fin m → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin m) (Fin (triangleDim n - e)) ℝ) :
    constraints (shiftRows V P (kernelMatrix B)) Y₀ = constraints V Y₀ := by
  let C : Matrix (Sym2 (Fin n)) (Fin (triangleDim n - e)) ℝ :=
    Matrix.of fun c k => (B (Fintype.equivFin _ c) k : ℝ)
  have horth : Cᵀ *ᵥ traceCoeff Y₀ = 0 := by
    funext k
    have h := hB.trace_orthogonal hy k
    rw [kernelMatrix, trace_fromEntries] at h
    exact h
  exact split_constraints_of_orthogonal V P C Y₀ horth

/-- Second row of (split), with the Frobenius error as well as the
coefficient projection error. No positivity of the projection is required. -/
theorem kernel_split_y {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
    {Y : Matrix (Fin n) (Fin n) ℝ} (hn : 2 ≤ n) (hW : (n : ℝ) ^ 400 ≤ W)
    (hY : Y.IsSymm) (hQ : Admissible Q (matrixCoords Y) r)
    (ho : profile W (matrixCoords Y) r = Real.logb W (height Q) + 3 / 100 * (e : ℝ)) :
    ∃ B Y₀, KernelBasis W Q B ∧ Y₀.IsSymm ∧
      CoefficientProjection Q (matrixCoords Y) (matrixCoords Y₀) r ∧
      (∑ i, ∑ j, (Y i j - Y₀ i j) ^ 2) ≤ r ^ 2 ∧
      (∀ k, (kernelMatrix B k * Y₀).trace = 0) ∧
      ∀ {m : ℕ} (V : Fin m → Matrix (Fin n) (Fin n) ℝ)
        (P : Matrix (Fin m) (Fin (triangleDim n - e)) ℝ),
        constraints (shiftRows V P (kernelMatrix B)) Y₀ = constraints V Y₀ := by
  have hd : triangleDim n ≤ n ^ 2 := Contact.widths_le (Nat.zero_le _) true
  obtain ⟨B, hB⟩ := kernel_basis_of_minimizer hn hd hW hQ ho
  obtain ⟨u, hu⟩ := hQ.projection
  have hy : CoefficientProjection Q (matrixCoords Y) (matrixCoords (fromCoords u)) r := by
    rw [matrixCoords_fromCoords]
    exact hu
  exact ⟨B, fromCoords u, hB, fromCoords_symm u, hy,
    (matrixCoords_error hY (fromCoords_symm u)).trans hy.error,
    hB.trace_orthogonal hy.mem, fun {_} V P => hB.constraints hy.mem V P⟩

/-! ## Applying the comparison of grids to the two fixed bases -/

/-- Width of the second draw. -/
def secondWidth (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (30 / 100 : ℝ)⌋₊

/-- The first draw, shifted back from `Fin` to the enlarged integer interval. -/
abbrev FirstDraw (n m N : ℕ) :=
  Fin m × Sym2 (Fin n) → Fin (N + 2 * ⌈Real.sqrt N⌉₊)

def firstRows {N : ℕ} (V : FirstDraw n m N) : Fin m → Matrix (Fin n) (Fin n) ℝ :=
  gridRows fun a => ((V a).val : ℤ) - ⌈Real.sqrt N⌉₊

theorem secondWidth_pos {N : ℕ} (hn : 2 ≤ n) (hN : n ^ 17 ≤ N) : 0 < secondWidth N := by
  have h : 1 ≤ N := (one_le_pow₀ (by omega : 1 ≤ n)).trans hN
  apply Nat.le_floor
  rw [Nat.cast_one]
  exact Real.one_le_rpow (by exact_mod_cast h) (by norm_num)

private theorem second_entry {N : ℕ} (x : Fin (secondWidth N)) :
    |(x.val : ℤ)| ≤ (secondWidth N : ℤ) := by
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast x.isLt.le

/-- Grid comparison for the vector split with the prescribed uniform second draw. -/
theorem KernelBasis.grid_x {N : ℕ} {Q : Matrix (Fin e) (Fin m) ℤ}
    {B : Matrix (Fin m) (Fin (m - e)) ℤ} (hB : KernelBasis N Q B)
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hN : n ^ 17 ≤ N)
    (event : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Prop) :
    Grid.prob (fun U : Fin m × Sym2 (Fin n) → Fin N =>
      event (fun i => noise (fun j => U (i,j)))) ≤
    2 * Grid.prob (fun w : FirstDraw n m N × Grid.Sample n (m - e) (secondWidth N) =>
      event (shiftRows (firstRows w.1) (toReal B) (fun k => noise (w.2 k)))) := by
  letI : NeZero (secondWidth N) := ⟨(secondWidth_pos hn hN).ne'⟩
  have h := split_grid_comparison (Ψ := Grid.Sample n (m - e) (secondWidth N))
    (r := m - e) (x := 8 / 100) (y := 30 / 100) hn hm ((Nat.sub_le m e).trans hm)
    hN (by norm_num) (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
    (fun _ => B) (fun P k c => ((P k c).val : ℤ))
    (fun _ => hB.entry_le (by positivity)) (fun P k c => second_entry (P k c)) event
  simp only [Int.cast_natCast] at h
  exact h

/-- Grid comparison for the matrix split with the prescribed uniform second draw. -/
theorem KernelBasis.grid_y {N : ℕ} {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
    {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}
    (hB : KernelBasis N Q B) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hN : n ^ 17 ≤ N)
    (event : (Fin m → Matrix (Fin n) (Fin n) ℝ) → Prop) :
    Grid.prob (fun U : Fin m × Sym2 (Fin n) → Fin N =>
      event (fun i => noise (fun j => U (i,j)))) ≤
    2 * Grid.prob (fun w : FirstDraw n m N ×
        (Fin m → Fin (triangleDim n - e) → Fin (secondWidth N)) =>
      event (shiftRows (firstRows w.1) (Matrix.of fun i k => ((w.2 i k).val : ℝ))
        (kernelMatrix B))) := by
  letI : NeZero (secondWidth N) := ⟨(secondWidth_pos hn hN).ne'⟩
  have hd : triangleDim n ≤ n ^ 2 := Contact.widths_le hm true
  have h := split_grid_comparison (Ψ := Fin m → Fin (triangleDim n - e) → Fin (secondWidth N))
    (r := triangleDim n - e) (x := 30 / 100) (y := 8 / 100)
    hn hm ((Nat.sub_le _ e).trans hd) hN (by norm_num) (Nat.floor_le (by positivity))
    (Nat.floor_le (by positivity))
    (fun P => Matrix.of fun i k => ((P i k).val : ℤ))
    (fun _ k c => B (Fintype.equivFin _ c) k)
    (fun P i k => second_entry (P i k))
    (fun _ k c => hB.entry_le (by positivity) (Fintype.equivFin _ c) k) event
  have hcast (P : Fin m → Fin (triangleDim n - e) → Fin (secondWidth N)) :
      (Matrix.of fun i k => ((P i k).val : ℤ)).map (Int.cast : ℤ → ℝ) =
        Matrix.of fun i k => ((P i k).val : ℝ) := by
    ext i k
    simp
  simp only [hcast] at h
  exact h

end SmoothedSDP.Lattice
