import SmoothedSDP.YContacts
import SmoothedSDP.GridProduct

/-!
# Applying the first matrix test and conditioning on the second draw

A record can impose any further restriction on the exceptional inputs.
The remaining probability assumption concerns only the independent
second draw, after fixing the entire first draw.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix
variable {n m N ℓ e H : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ r : ℝ} {s u : ℕ}
variable {Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ}
variable {B : Matrix (Fin (triangleDim n)) (Fin (triangleDim n - e)) ℤ}

def firstCenter (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (H : ℕ)
    (j : Fin m) (k : Fin (triangleDim n)) : ℝ :=
  Grid.entries (A j) ((Fintype.equivFin _).symm k) - ⌈Real.sqrt H⌉₊

omit [NeZero n] [NeZero m] in
private theorem first_match (A : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (U : Grid.Sample n m H) (V : FirstDraw n m H)
    (P : Matrix (Fin m) (Fin (triangleDim n - e)) ℝ)
    (hh : ∀ j, Grid.noise (U j) = Grid.shiftRows (firstRows V) P (kernelMatrix B) j)
    (j : Fin m) (k : Fin (triangleDim n)) :
    Grid.entries (A j + Grid.noise (U j)) ((Fintype.equivFin _).symm k) =
      firstCenter A H j k + ((firstReindex n m H V j k).val : ℝ) + (toReal B *ᵥ P j) k := by
  obtain ⟨c,rfl⟩ := (Fintype.equivFin (Sym2 (Fin n))).surjective k
  induction c using Sym2.ind with
  | _ i k =>
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i k) (hh j)
    change Grid.noise (U j) i k = Grid.shiftRows (firstRows V) P (kernelMatrix B) j i k at h
    rw [first_shift_entry] at h
    rw [Grid.entries_add, Pi.add_apply, firstCenter, firstReindex_apply,
      Equiv.symm_apply_apply, Grid.entries_apply (Grid.noise_symm _), h]
    ring

omit [NeZero n] [NeZero m] in
theorem perturbed_entry_bound (hℓ : ℓ ≤ N)
    (hf : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N)
    (U : Perturbation n m ℓ) (j : Fin m) (i k : Fin n) :
    |perturbed A U j i k| ≤ (2 : ℝ) ^ (N + 1) := by
  have hu : (U j s(i,k)).val ≤ 2 ^ N :=
    (U j s(i,k)).isLt.le.trans (Nat.pow_le_pow_right (by decide) hℓ)
  change |A j i k + ((U j s(i,k)).val : ℝ)| ≤ _
  rw [pow_succ, mul_two]
  refine (abs_add_le _ _).trans (add_le_add (hf j i k) ?_)
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hu

theorem fixed_y_product (w : Contacts hA h₀ b dual N ℓ)
    (hQ : Function.Surjective Q.mulVec) (hB : KernelBasis ((2 : ℝ) ^ ℓ) Q B)
    (hn : 2 ≤ n) (hnN : n ≤ N) (hm : m ≤ n ^ 2)
    (hw : (n : ℝ) ^ 400 ≤ (2 : ℝ) ^ ℓ) (hℓ : ℓ ≤ N)
    (hf : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N)
    (f : ↥(badGrid hA h₀ b dual N ℓ) → Prop)
    (hsub : ∀ U, f U → yContact w Q ξ s u U) (hr : 0 ≤ r)
    (hsecond : ∀ V, Grid.prob (secondDrawEvent (badGrid hA h₀ b dual N ℓ) f B V) ≤ r) :
    SmoothedSDP.prob (part (badGrid hA h₀ b dual N ℓ) f) ≤
      2 * ((Real.exp (31 * (m : ℝ)) *
        (((2 : ℝ) ^ ℓ) ^ (-beta ((2 : ℝ) ^ ℓ) (true,s,e,u) - 4 / 100)) ^ (m - (e + 1))) * r) := by
  have hw' : n ^ 17 ≤ 2 ^ ℓ := by
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact_mod_cast (pow_le_pow_right₀ hn₁ (by decide : 17 ≤ 400)).trans hw
  have hB' : KernelBasis ((2 ^ ℓ : ℕ) : ℝ) Q B := by push_cast; exact hB
  have hsize := first_size hn hw'
  have hc : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by simp
  let q := firstCenter A (2 ^ ℓ)
  let X := firstReindex n m (2 ^ ℓ)
  let P := fun V => yProjected w Q B ξ s u q (X V)
  refine grid_product_y hB' hn hm hw' _ f P ?_ hr ?_ hsecond
  · have he := prob_equiv_of_iff X (P := P) (R := yProjected w Q B ξ s u q) (fun _ => Iff.rfl)
    rw [he]
    exact y_projected_bound w hQ hB q hn hnN hm hw hℓ
      (by rw [← hc]; exact hsize.1) (by rw [← hc]; exact hsize.2)
      (perturbed_entry_bound hℓ hf)
  · rintro V Z ⟨U,hU,he⟩
    let M : Matrix (Fin m) (Fin (triangleDim n - e)) ℝ :=
      Matrix.of fun i k => ((Z i k).val : ℝ)
    exact ⟨U, hsub U hU, fun j => M j, first_match A U.val V M he⟩

end SmoothedSDP.Lattice
