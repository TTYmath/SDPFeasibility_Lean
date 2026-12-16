import SmoothedSDP.ExactMass
import SmoothedSDP.MacaulayEntries
import Mathlib.Tactic.Linarith

/-!
# Weighted coefficient bound for the elimination determinant

Every entry is affine in the deformation parameter. Its weighted mass is
controlled by the mass of H and the chosen degree bound. Applying the
determinant estimate costs one factor for each row and a factorial.
-/

namespace SmoothedSDP.Macaulay
open Exact Exact.Mass

variable {m n M : ℕ} {R : Type} [CommRing R] [Mass R]

theorem P_mass_bound (D : ℕ) (H : MvPolynomial (Fin m) R) (hdeg : H.totalDegree ≤ D) :
    w (P D H) ≤ (Fintype.card (Index m D)).factorial *
      ((D + 1) * w H + 2 * (D + 1)) ^ Fintype.card (Index m D) := by
  unfold P
  apply wDet
  intro a b
  have hL : w (L D H a b) ≤ (D + 1) * w H := by
    rcases L_cases D H hdeg a b with he | ⟨r,hr,u,_,he⟩
    · rw [he, Mass.zero]
      exact Nat.zero_le _
    rw [he]
    refine (Mass.mul _ _).trans (Nat.mul_le_mul ((wNat r).trans hr) ?_)
    simpa only [mul_one] using multi_coeff H u
  have hT : w (T D R a b) ≤ D + 1 := by
    obtain ⟨r,hr,he⟩ := T_cases D R a b
    rw [he]
    exact (wNat r).trans hr
  simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact (wSub _ _).trans (Nat.add_le_add ((uni_C _).trans hL)
    ((Mass.mul _ _).trans (Nat.mul_le_mul uni_X ((uni_C _).trans hT))))

private theorem row_count (hn : 2 ≤ n) (hmn : m < n * (n + 1) / 2) :
    Fintype.card (Index m (2 * (n + 1 + 2 * m) + 1)) ≤ (n ^ m) ^ 9 := by
  let D := 2 * (n + 1 + 2 * m) + 1
  have hm : m ≤ n ^ 2 := by
    have h : n * (n + 1) ≤ 2 * n ^ 2 := by nlinarith
    omega
  have hn₂ : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  have hd : D + 2 ≤ n ^ 6 := by
    have h : 16 * n ^ 2 ≤ n ^ 6 := by
      rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 4)
    unfold D
    omega
  have hsum : m * D + D + 2 ≤ n ^ 9 := by
    have h₁ : m * D ≤ n ^ 8 := by
      rw [show (8 : ℕ) = 2 + 6 from rfl, pow_add]
      exact Nat.mul_le_mul hm (le_trans (Nat.le_add_right _ _) hd)
    have h₂ : n ^ 6 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₃ : 2 * n ^ 8 ≤ n ^ 9 := by
      rw [pow_succ' n 8]
      exact Nat.mul_le_mul_right _ hn
    omega
  refine (Index_card_le m D).trans ((Nat.pow_le_pow_left hsum m).trans_eq ?_)
  rw [← pow_mul, ← pow_mul, Nat.mul_comm 9 m]

private theorem absorb {r D Z : ℕ} (hZ : 2 ≤ Z) (hM : M ≤ Z)
    (hr : r ≤ Z ^ 20) (hd : D + 1 ≤ Z ^ 20) :
    r.factorial * ((D + 1) * 2 ^ (M ^ 20) + 2 * (D + 1)) ^ r ≤ 2 ^ (Z ^ 100) := by
  let u := Z ^ 20
  have hu : 2 ≤ u := hZ.trans (Nat.le_self_pow (by decide) _)
  have hau : u ≤ 2 ^ u := Nat.lt_two_pow_self.le
  have hd' : D + 1 ≤ 2 ^ u := hd.trans hau
  have he : (D + 1) * 2 ^ (M ^ 20) + 2 * (D + 1) ≤ 2 ^ (u + u + 1) := by
    rw [pow_succ 2 (u + u), mul_two, pow_add 2 u u]
    exact Nat.add_le_add
      (Nat.mul_le_mul hd' (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left hM 20)))
      (Nat.mul_le_mul (hu.trans hau) hd')
  have hfac := (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (hr.trans hau) r)
  refine (Nat.mul_le_mul hfac (Nat.pow_le_pow_left he r)).trans ?_
  rw [← mul_pow, ← pow_add, ← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have h₁ : u + (u + u + 1) ≤ Z ^ 22 := by
    rw [show (22 : ℕ) = 2 + 20 from rfl, pow_add]
    exact (show u + (u + u + 1) ≤ 4 * u by omega).trans
      (Nat.mul_le_mul_right u (Nat.pow_le_pow_left hZ 2))
  refine (Nat.mul_le_mul h₁ hr).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by decide)

/-- Uniform mass bound for the degree used in the exact reduction. -/
theorem P_mass (hn : 2 ≤ n) (hm : 1 ≤ m) (hmn : m < n * (n + 1) / 2)
    (hnM : n ≤ M) (hmM : m ≤ M) (H : MvPolynomial (Fin m) R)
    (hdeg : H.totalDegree ≤ 2 * (n + 1 + 2 * m) + 1) (hw : w H ≤ 2 ^ (M ^ 20)) :
    w (P (2 * (n + 1 + 2 * m) + 1) H) ≤ 2 ^ ((n ^ m * M) ^ 100) := by
  let D := 2 * (n + 1 + 2 * m) + 1
  let Z := n ^ m * M
  have hx : n ^ m ≤ Z := Nat.le_mul_of_pos_right _ (by omega)
  have hM : M ≤ Z := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hZ := (hn.trans (Nat.le_self_pow (Nat.ne_of_gt hm) n)).trans hx
  have hr : Fintype.card (Index m D) ≤ Z ^ 20 :=
    (row_count hn hmn).trans ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  have hd : D + 1 ≤ Z ^ 20 := by
    have hw₁ : D + 1 ≤ 16 * M := by unfold D; omega
    have hw₂ : 16 * M ≤ M ^ 5 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hn.trans hnM) 4)
    exact hw₁.trans (hw₂.trans ((Nat.pow_le_pow_left hM _).trans
      (Nat.pow_le_pow_right (by omega) (by decide))))
  refine (P_mass_bound D H hdeg).trans (le_trans ?_ (absorb hZ hM hr hd))
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _) _)

end SmoothedSDP.Macaulay
