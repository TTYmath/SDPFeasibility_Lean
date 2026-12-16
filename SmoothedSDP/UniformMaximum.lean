import SmoothedSDP.UniformSolvers

/-!
# Rational comparisons, ties, and finite maxima

A batched evaluation of a maximum can mark every maximizer and average
the marked values. This avoids any assumption about a sorting routine.
-/
namespace SmoothedSDP.Uniform
open Tape Finset

variable {I : Type} [Fintype I]

def mark (v : I → ℚ) (i : I) : ℚ :=
  ∏ j, if v i < v j then (0 : ℚ) else 1

theorem mark_one {v : I → ℚ} {i : I} (h : ∀ j, v j ≤ v i) : mark v i = 1 :=
  prod_eq_one fun j _ => if_neg (h j).not_gt

theorem mark_zero {v : I → ℚ} {i j : I} (h : v i < v j) : mark v i = 0 :=
  prod_eq_zero (mem_univ j) (if_pos h)

theorem average_max [Nonempty I] (v : I → ℚ) :
    (∑ i, mark v i * v i) / (∑ i, mark v i) = faceEstimate v := by
  obtain ⟨u,_,hu⟩ := exists_mem_eq_sup' univ_nonempty v
  have h (i) : v i ≤ v u := hu ▸ le_sup' v (mem_univ i)
  have hp : 0 < ∑ i, mark v i := by
    refine sum_pos' (fun i _ => ?_) ⟨u,mem_univ _,by rw [mark_one h]; norm_num⟩
    rcases (h i).eq_or_lt with he | hl
    · rw [mark_one (v := v) (i := i) (by rw [he]; exact h)]
      exact zero_le_one
    · rw [mark_zero hl]
  rw [faceEstimate, hu, div_eq_iff hp.ne', mul_sum]
  apply sum_congr rfl
  intro i _
  rcases (h i).eq_or_lt with he | hl
  · rw [he,mul_comm]
  · rw [mark_zero hl,zero_mul,mul_zero]

variable {α : Type} {c : Ctx α} {q t : α → ℚ} [Basic] [Closure]

theorem Q.negative (h : Q c q) : Fast c (fun a => [decide (q a < 0)]) := by
  change Fast c (fun a => decide ((q a).num < 0) :: _) at h
  apply h.head.congr
  intro a
  have hlt : q a < 0 ↔ (q a).num < 0 := by
    rw [Rat.lt_iff]
    simp
  simp only [hlt]

theorem Q.lt (h : Q c q) (g : Q c t) :
    Fast c (fun a => [decide (q a < t a)]) :=
  (h.sub g).negative.congr fun a => by simp

theorem Q.abs (h : Q c q) : Q c (fun a => |q a|) := by
  refine (Q.select (b := fun a => decide (q a < 0)) h.negative h.neg h).congr ?_
  intro a
  by_cases ha : q a < 0
  · simp [ha,abs_of_neg ha]
  · simp [ha,abs_of_nonneg (not_lt.mp ha)]

theorem Q.max (h : Q c q) (g : Q c t) : Q c (fun a => max (q a) (t a)) := by
  refine (Q.select (b := fun a => decide (q a < t a)) (h.lt g) g h).congr ?_
  intro a
  rcases lt_or_ge (q a) (t a) with ha|ha
  · simp [ha,max_eq_right ha.le]
  · simp [ha.not_gt,max_eq_left ha]

variable {ι : α → Type} [∀ a, Code (ι a)] [∀ a, Fintype (ι a)] {v : ∀ a, ι a → ℚ}

theorem ReadyVector.marks (hi : Enum c ι) (hv : ReadyVector c v) :
    ReadyVector c (fun a => mark (v a)) := by
  refine assembleVector hi _ ?_
  intro β d r hr i hk
  refine Q.prod (hi.pull hr) _ ?_
  intro γ e s hs j hj
  have h := ((hv.pull hr).get hk).pull hs
  have g := (hv.pull (hr.trans hs)).get hj
  refine (Q.select (b := fun a => decide (v (r (s a)) (i (s a)) < v (r (s a)) (j a)))
    (h.lt g) (Q.const e 0) (Q.const e 1)).congr ?_
  intro a
  simp

theorem ReadyVector.maximum [∀ a, Nonempty (ι a)] (hi : Enum c ι) (hv : ReadyVector c v) :
    Q c (fun a => faceEstimate (v a)) := by
  have hw := hv.marks hi
  have hn := Q.sum hi (fun a i => mark (v a) i * v a i) fun r hr i hk =>
    ((hw.pull hr).get hk).mul ((hv.pull hr).get hk)
  have hd := Q.sum hi (fun a i => mark (v a) i) fun r hr i hk => (hw.pull hr).get hk
  exact (hn.div hd).congr fun a => congrArg Binary.rational (average_max (v a))

theorem Q.maximum [∀ a, Nonempty (ι a)] (hi : Enum c ι) (v : ∀ a, ι a → ℚ)
    (body : ∀ {β : Type} {d : Ctx β} (r : β → α), Pull d c r →
      ∀ i : ∀ b, ι (r b), Key d i → Q d (fun b => v (r b) (i b))) :
    Q c (fun a => faceEstimate (v a)) :=
  ReadyVector.maximum hi (assembleVector hi v body)

end SmoothedSDP.Uniform
