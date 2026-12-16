import SmoothedSDP.DetEncoding
import SmoothedSDP.UniformMaximum

/-!
# Uniform selection from a finite list of queries

An admissible index survives exactly when there is no admissible index
with a smaller value, or with the same value and a smaller index.
Thus matrix entries can be selected independently without mixing ties.
-/

namespace SmoothedSDP.Uniform
open Finset

variable {t : ℕ}

private def compareQuery (b : Bool) (x y : ℚ) (i j : Fin (t + 1)) : ℚ :=
  if b then 1 else if y < x then 0 else if x < y then 1 else if j < i then 0 else 1

private def pickWeight (bad : Fin (t + 1) → Bool) (v : Fin (t + 1) → ℚ) (i : Fin (t + 1)) : ℚ :=
  if bad i then 0 else ∏ j, compareQuery (bad j) (v i) (v j) i j

/-- Select the first feasible minimizer, or the zero matrix if none exists. -/
def pick {J : Type} (X : Fin (t + 1) → Matrix J J ℚ)
    (bad : Fin (t + 1) → Bool) (v : Fin (t + 1) → ℚ) : Matrix J J ℚ :=
  Matrix.of fun x y => ∑ i, pickWeight bad v i * X i x y

theorem pick_all_bad {J : Type} (X : Fin (t + 1) → Matrix J J ℚ)
    (bad : Fin (t + 1) → Bool) (v : Fin (t + 1) → ℚ) (h : ∀ i, bad i = true) :
    pick X bad v = 0 := by
  ext x y
  simp [pick, pickWeight, h]

theorem pick_spec {J : Type} (X : Fin (t + 1) → Matrix J J ℚ)
    (bad : Fin (t + 1) → Bool) (v : Fin (t + 1) → ℚ) (h : ∃ i, bad i = false) :
    ∃ i, pick X bad v = X i ∧ bad i = false ∧ ∀ j, bad j = false → v i ≤ v j := by
  let S := univ.filter fun i => bad i = false
  have hs (i) : i ∈ S ↔ bad i = false := by simp [S]
  obtain ⟨u,hu,hmin⟩ := exists_min_image S v (by simpa [Finset.Nonempty,hs] using h)
  let T := S.filter fun i => v i = v u
  have ht : T.Nonempty := ⟨u, mem_filter.mpr ⟨hu,rfl⟩⟩
  let i := T.min' ht
  obtain ⟨hi,hiu⟩ := mem_filter.mp (show i ∈ T from T.min'_mem ht)
  have hib := (hs i).mp hi
  have hle (j) (hj : bad j = false) : v i ≤ v j := hiu ▸ hmin j ((hs j).mpr hj)
  have htie (j) (hj : bad j = false) (he : v i = v j) : i ≤ j :=
    T.min'_le j (mem_filter.mpr ⟨(hs j).mpr hj,he.symm.trans hiu⟩)
  have hone : pickWeight bad v i = 1 := by
    rw [pickWeight, if_neg (by simp [hib])]
    apply prod_eq_one
    intro j _
    cases hj : bad j with
    | true => simp [compareQuery]
    | false =>
      rcases (hle j hj).eq_or_lt with he | hl
      · simp [compareQuery, he, (htie j hj he).not_gt]
      · simp [compareQuery, hl, hl.not_gt]
  have hzero (j) (hji : j ≠ i) : pickWeight bad v j = 0 := by
    by_cases hj : bad j = true
    · simp [pickWeight, hj]
    have hb : bad j = false := by simpa using hj
    rw [pickWeight, if_neg hj]
    apply prod_eq_zero (mem_univ i)
    rcases (hle j hb).eq_or_lt with he | hl
    · have hij := lt_of_le_of_ne (htie j hb he) (Ne.symm hji)
      simp [compareQuery, hib, he, hij]
    · simp [compareQuery, hib, hl]
  refine ⟨i,?_,hib,hle⟩
  ext x y
  simp only [pick, Matrix.of_apply]
  rw [sum_eq_single i, hone, one_mul]
  · intro j _ hji
    rw [hzero j hji, zero_mul]
  · simp

section
variable {α : Type} {c : Ctx α} {t : α → ℕ} [Basic] [Closure]

private theorem compareQuery_ready {b : α → Bool} {x y : α → ℚ}
    {i j : ∀ a, Fin (t a + 1)} (hb : Key c b) (hx : Q c x) (hy : Q c y)
    (hi : Key c i) (hj : Key c j) :
    Q c (fun a => compareQuery (b a) (x a) (y a) (i a) (j a)) := by
  have hu : N c (fun a => (i a).val) := hi
  have hw : N c (fun a => (j a).val) := hj
  have ht := Q.select (b := fun a => decide (((j a).val : ℚ) < (i a).val))
    (hw.rat.lt hu.rat) (Q.const c 0) (Q.const c 1)
  have hl := Q.select (b := fun a => decide (x a < y a)) (hx.lt hy) (Q.const c 1) ht
  have hr := Q.select (b := fun a => decide (y a < x a)) (hy.lt hx) (Q.const c 0) hl
  exact (Q.select hb (Q.const c 1) hr).congr fun a => by simp [compareQuery]

variable {bad : ∀ a, Fin (t a + 1) → Bool} {v : ∀ a, Fin (t a + 1) → ℚ}

private theorem pickWeight_ready
    (hb : Fast c (fun a => table fun i => [bad a i])) (hv : ReadyVector c v) :
    ReadyVector c (fun a => pickWeight (bad a) (v a)) := by
  have ht := Fast.keys (f := fun a i => [bad a i]) hb
  refine assembleVector ht _ ?_
  intro β d r hr i hi
  have hbi : Key d (fun z => bad (r z) (i z)) :=
    Fast.lookup (f := fun z j => [bad (r z) j]) (hb.pull hr) hi
  unfold pickWeight
  refine Q.select hbi (Q.const d 0) ?_
  refine Q.prod (ht.pull hr) _ ?_
  intro γ e s hs j hj
  have hbj : Key e (fun z => bad (r (s z)) (j z)) :=
    Fast.lookup (f := fun z l => [bad (r (s z)) l]) (hb.pull (hr.trans hs)) hj
  exact compareQuery_ready hbj (((hv.pull hr).get hi).pull hs)
    ((hv.pull (hr.trans hs)).get hj) (hi.pull hs) hj

theorem pick_ready {J : α → Type} [∀ a, Code (J a)]
    {X : ∀ a, Fin (t a + 1) → Matrix (J a) (J a) ℚ}
    (hx : Fast c (fun a => table fun i => mat (X a i)))
    (hb : Fast c (fun a => table fun i => [bad a i])) (hv : ReadyVector c v) :
    ReadyMatrix c (fun a => pick (X a) (bad a) (v a)) := by
  have ht := Fast.keys (f := fun a i => [bad a i]) hb
  have hz : ReadyMatrix c (fun a => X a 0) :=
    Fast.lookup (f := fun a i => mat (X a i)) hx (Key.firstFin c t)
  have hw := pickWeight_ready hb hv
  refine assembleMatrix hz.keys _ ?_
  intro β d r hr i j hi hj
  simp only [pick, Matrix.of_apply]
  refine Q.sum (ht.pull hr) _ ?_
  intro γ e s hs l hl
  have hM : ReadyMatrix e (fun z => X (r (s z)) (l z)) :=
    Fast.lookup (f := fun z k => mat (X (r (s z)) k)) (hx.pull (hr.trans hs)) hl
  exact ((hw.pull (hr.trans hs)).get hl).mul (hM.get (hi.pull hs) (hj.pull hs))

end
end SmoothedSDP.Uniform
