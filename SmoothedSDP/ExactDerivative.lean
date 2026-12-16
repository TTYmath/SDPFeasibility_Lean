import SmoothedSDP.MacaulayMatrix
import SmoothedSDP.Bezout
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! The pure-power deformation gives exactly the derivative equations
represented in the coefficient matrix. -/
noncomputable section
namespace SmoothedSDP.Exact
open MvPolynomial Finset
variable {m : ℕ} {R : Type} [CommRing R]

private theorem differentiate (f : R →+* ℝ) (H : MvPolynomial (Fin m) R)
    (x : Fin m → ℝ) (j : Fin m) :
    fderiv ℝ (fun y => eval₂Hom f y H) x (Pi.single j 1) = eval₂Hom f x (pderiv j H) := by
  have hd (p : MvPolynomial (Fin m) R) : DifferentiableAt ℝ (fun y => eval₂Hom f y p) x := by
    have hc := (Roots.eval_contDiff (MvPolynomial.map f p)).differentiable one_ne_zero x
    simp only [eval_map] at hc
    exact hc
  induction H using MvPolynomial.induction_on with
  | C c =>
    simp only [eval₂Hom_C,pderiv_C,map_zero]
    rw [(hasFDerivAt_const (𝕜 := ℝ) _ x).fderiv]
    rfl
  | add p q hp hq =>
    simp only [map_add]
    rw [fderiv_fun_add (hd p) (hd q), add_apply,hp,hq]
  | mul_X p i hp =>
    have hX := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin m => ℝ) i x
    have he : eval₂Hom f x (pderiv j (X i : MvPolynomial (Fin m) R)) =
        (Pi.single j (1 : ℝ) : Fin m → ℝ) i := by
      by_cases hij : i = j
      · subst i
        rw [pderiv_X_self, map_one, Pi.single_eq_same]
      · rw [pderiv_X_of_ne hij, map_zero, Pi.single_eq_of_ne hij]
    simp only [map_mul,eval₂Hom_X',pderiv_mul,map_add,he]
    rw [fderiv_fun_mul (hd p) hX.differentiableAt,hX.fderiv,add_apply,smul_apply,smul_apply,
      ContinuousLinearMap.proj_apply,hp,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (x i)]

def penalty (D : ℕ) (x : Fin m → ℝ) := 1 + ∑ i, x i ^ (D + 1)

theorem penalty_cont (D : ℕ) : Continuous (penalty (m := m) D) := by
  unfold penalty
  fun_prop

theorem penalty_pos {D : ℕ} (hD : Even (D + 1)) (x : Fin m → ℝ) : 0 < penalty D x :=
  add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => hD.pow_nonneg _)

theorem tangency_gradient (D : ℕ) (H : MvPolynomial (Fin m) R)
    (f : R →+* ℝ) (δ : ℝ) (x : Fin m → ℝ)
    (hmax : IsLocalMax (fun y => eval₂Hom f y H - δ * penalty D y) x) (i : Fin m) :
    eval₂ f x (pderiv i H) = δ * ((D+1:ℕ) : ℝ) * x i ^ D := by
  let G : MvPolynomial (Fin m) ℝ := 1 + ∑ j, (X j) ^ (D + 1)
  let J := MvPolynomial.map f H - C δ * G
  have he : (fun y => eval₂Hom (RingHom.id ℝ) y J) =
      fun y => eval₂Hom f y H - δ * penalty D y := by
    funext y
    change eval y J = _
    simp only [J,G,map_sub,map_mul,eval_map,eval_C,map_add,map_one,map_sum,map_pow,eval_X]
    rfl
  have hj := differentiate (RingHom.id ℝ) J x i
  rw [he,hmax.fderiv_eq_zero] at hj
  have hg : pderiv i G = ((D+1:ℕ) : ℝ) • (X i : MvPolynomial (Fin m) ℝ) ^ D := by
    unfold G
    rw [map_add,Derivation.map_one_eq_zero,map_sum,zero_add,sum_eq_single i]
    · rw [pderiv_pow, pderiv_X_self, mul_one, Nat.add_sub_cancel, smul_eq_C_mul]
      simp
    · intro j _ hji
      rw [pderiv_pow,pderiv_X_of_ne hji,mul_zero]
    · simp
  change (0 : ℝ) = eval x (pderiv i J) at hj
  simp only [J,map_sub,pderiv_mul,pderiv_C,zero_mul,zero_add,hg,pderiv_map,
    eval_map,map_mul,eval_C,smul_eq_C_mul,map_pow,eval_X] at hj
  rw [mul_assoc]
  exact sub_eq_zero.mp hj.symm

end SmoothedSDP.Exact
