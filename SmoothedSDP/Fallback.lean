import SmoothedSDP.OneShot

/-!
# What can cause an exact call?

A preliminary success rules out the call. Every other fallback either
has a short input code or lies in the event of Proposition 2.
-/
noncomputable section
namespace SmoothedSDP.Work
open PK Sign Binary Finset

variable {n m h ℓ : ℕ} [NeZero n] [NeZero m] (alg : Algorithms h)
  (A₀ : Matrix (Fin n) (Fin n) ℚ) (b : Fin m → ℚ) (A : RatTuple n m)
  (hA : ∀ i, (realTuple A i).IsHermitian) (h₀ : (A₀.map (Rat.cast : ℚ → ℝ)).IsHermitian)
local notation "v" => (fun i => (b i : ℝ))
local notation "N" => gridSize A₀ b A ℓ

def residual (dual : Bool) (ℓ : ℕ) : Finset (Perturbation n m ℓ) :=
  if quick A₀ b alg.pk dual then ∅
  else exceptional (statistic hA h₀ v dual) (precision n (gridSize A₀ b A ℓ))

theorem residual_tail (dual : Bool) (hdim : m < n * (n + 1) / 2)
    (hcut : 10000000000 ≤ m) (hgrid : (n : ℝ) ^ (100000000 : ℝ) ≤ (2 : ℝ) ^ ℓ) :
    prob (residual alg A₀ b A hA h₀ dual ℓ) ≤
      ((2 : ℝ) ^ ℓ) ^ (-((1 / 10000000000 : ℝ) * m)) := by
  unfold residual
  split
  · simp only [prob,card_empty,Nat.cast_zero,zero_div]
    positivity
  · rename_i hp
    have hf := mt (preliminary_iff A₀ b dual h₀).mpr (mt (quick_iff A₀ b alg.pk h₀ dual).mpr hp)
    have ht := proposition2 A₀ b A hA h₀ hdim hcut hgrid
    cases dual with
    | false =>
      apply ht.1
      intro hz
      apply hf
      simp only [Bool.false_eq_true,if_false]
      funext i
      simp [hz]
    | true => exact ht.2 (by simpa only [if_true] using hf)

theorem fallback (dual : Bool) (U : Perturbation n m ℓ)
    (hs : U ∉ shortDraw A₀ b A ℓ) (he : U ∉ residual alg A₀ b A hA h₀ dual ℓ) :
    fast alg A₀ b (perturbedRat A U) dual ≠ none := by
  have hl : ℓ ≤ denseSize A₀ b (perturbedRat A U) := by
    simpa only [shortDraw,mem_filter,mem_univ,true_and,not_lt] using hs
  unfold fast
  split
  · exact fun h => nomatch h
  · rename_i hp
    intro hf
    have hq := (certify_none _ _ _).mp hf
    have hδ := request_adequate A₀ b A U hl
    rw [tolerance_cast] at hδ
    have hb := switch ((value_on_grid alg A₀ b A hA h₀ dual U).trans hδ) (hq.trans hδ)
    exact he (by rw [residual,if_neg hp]; exact mem_filter.mpr ⟨mem_univ _,hb⟩)

include hA h₀ in
theorem grid_correct (dual : Bool) (hn : 2 ≤ n) (U : Perturbation n m ℓ) :
    let X := perturbedRat A U
    decideSDP alg A₀ b X dual = true ↔
      feasible (realTuple X) (A₀.map (Rat.cast : ℚ → ℝ)) v dual := by
  have he : realTuple (perturbedRat A U) = perturbed (realTuple A) U := cast_perturbedRat A U
  exact correct alg A₀ b _ (he.symm ▸ symmetric hA U) h₀ hn dual

end SmoothedSDP.Work
