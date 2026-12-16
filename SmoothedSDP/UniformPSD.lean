import SmoothedSDP.DetTime
import SmoothedSDP.UniformScale
import SmoothedSDP.FLPSD

/-!
# Preliminary tests by rational arithmetic

Run the determinant recurrence up to each requested coefficient. The
maximum of their negatives is nonpositive exactly for PSD inputs.
-/

namespace SmoothedSDP.Uniform

variable {α : Type} {c : Ctx α} {n m : α → ℕ}
  {A : ∀ a, Matrix (Fin (n a)) (Fin (n a)) ℚ}
  {b : ∀ a, Fin (m a) → ℚ} [Basic] [Closure]

theorem Det.coefficient {k : α → ℕ} (hk : N c k)
    (hkn : ∀ a, k a ≤ n a) (hA : ReadyMatrix c A) :
    Q c (fun a => FL.coef (A a) (k a)) := by
  have hl := hA.length.add (Poly.const c 2)
  have hs := Fast.iterate (fun a => state (A a)) hk (start hA) (step A)
    (budget_poly hl) (fun a i hi => state_bound (A a)
      (by rw [Fintype.card_fin]; exact hi.trans (hkn a))
      (Nat.le_add_right _ _) (Nat.le_add_left _ _))
  unfold state at hs
  exact hs.second.second.second

theorem Q.nonpositive {v : α → ℚ} (hv : Q c v) :
    Fast c (fun a => [decide (v a ≤ 0)]) := by
  have ht := (Q.const c 0).lt hv
  refine (ht.cond (Fast.const c [false]) (Fast.const c [true])).congr ?_
  intro a
  by_cases h : 0 < v a
  · simp [h, h.not_ge]
  · simp [h, not_lt.mp h]

theorem Q.negCoefMax [∀ a, NeZero (n a)] (hn : N c n) (hA : ReadyMatrix c A) :
    Q c (fun a => faceEstimate fun j : Fin (n a) => -FL.coef (A a) (j.val + 1)) := by
  refine Q.maximum hn.fin _ ?_
  intro β d r hr j hj
  have hk : N d (fun z => (j z).val) := hj
  exact (Det.coefficient hk.succ (fun z => (j z).isLt) (hA.pull hr)).neg

/-- The preliminary primal and dual tests use only the rational machine library.
The response specification identifies the answer with the scheduled test. -/
theorem quick_without_pk [∀ a, NeZero (n a)] [∀ a, NeZero (m a)]
    {h : ℕ} {R : Responses h} (hn : N c n) (hm : N c m)
    (hA : ReadyMatrix c A) (hb : ReadyVector c b)
    (h₀ : ∀ a, ((A a).map (Rat.cast : ℚ → ℝ)).IsHermitian)
    (dual : Bool) :
    Fast c (fun a => [PK.quick (A a) (b a) R.full.pk dual]) := by
  cases dual with
  | false =>
    refine (Q.vectorMax hm hb).nonpositive.congr ?_
    intro a
    exact congrArg (fun t => [t]) (check_zero (b a)).symm
  | true =>
    refine (Q.negCoefMax hn hA).nonpositive.congr ?_
    intro a
    apply congrArg (fun t => [t])
    apply Bool.eq_iff_iff.mpr
    rw [PK.quick_iff _ _ _ (h₀ a), preliminary_iff _ _ _ (h₀ a), if_pos rfl,
      FL.psd_iff _ (h₀ a), decide_eq_true_eq, faceEstimate_le]
    simp

end SmoothedSDP.Uniform
