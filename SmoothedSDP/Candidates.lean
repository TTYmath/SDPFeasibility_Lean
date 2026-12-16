import SmoothedSDP.Multi

/-!
# Independent tests for a candidate list in Lemma 10

Here the selected rows have been exposed. A finite set of candidates
depends on these rows only. We allow any finite common law on Ω, including
nonuniform laws, for all the remaining independent draws.
-/
noncomputable section
namespace SmoothedSDP.Multi
open Finset

variable {Ω : Type*} [Fintype Ω]

open Classical in
/-- Total mass of an event under a finite nonnegative mass function. -/
def mass (w : Ω → ℝ) (P : Ω → Prop) := ∑ x, if P x then w x else 0

def joint {H : Type*} [Fintype H] {X : H → Type*} (w : ∀ h, X h → ℝ)
    (z : ∀ h, X h) := ∏ h, w h (z h)

theorem mass_joint {H : Type*} [Fintype H] [DecidableEq H]
    {X : H → Type*} [∀ h, Fintype (X h)]
    (w : ∀ h, X h → ℝ) (P : ∀ h, X h → Prop) :
    mass (joint w) (fun z => ∀ h, P h (z h)) = ∏ h, mass (w h) (P h) := by
  classical
  unfold mass joint
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  rw [Fintype.prod_ite_zero]
  congr 1

theorem mass_repeated (w : Ω → ℝ) (P : Ω → Prop) (k : ℕ) :
    mass (fun z : Fin k → Ω => ∏ i, w (z i)) (fun z => ∀ i, P (z i)) =
      mass w P ^ k := by
  have h := mass_joint (H := Fin k) (X := fun _ => Ω) (fun _ => w) (fun _ => P)
  rw [prod_const, card_univ, Fintype.card_fin] at h
  exact h

theorem mass_pair {X Y : Type*} [Fintype X] [Fintype Y]
    (v : X → ℝ) (w : Y → ℝ) (P : X → Prop) (Q : Y → Prop) :
    mass (fun z : X × Y => v z.1 * w z.2) (fun z => P z.1 ∧ Q z.2) =
      mass v P * mass w Q := by
  unfold mass
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl (fun x _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases h : P x <;> by_cases g : Q y <;> simp [h, g]

theorem mass_union {C : Type*} (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (S : Finset C) (P : C → Ω → Prop) :
    mass w (fun x => ∃ c ∈ S, P c x) ≤ ∑ c ∈ S, mass w (P c) := by
  classical
  unfold mass
  rw [sum_comm (s := S)]
  refine sum_le_sum fun x _ => ?_
  have h (c) (_ : c ∈ S) : 0 ≤ if P c x then w x else 0 := by split <;> simp [hw]
  split
  · rename_i hx
    obtain ⟨c, hc, hcx⟩ := hx
    simpa only [if_pos hcx] using single_le_sum h hc
  · exact sum_nonneg h

/-- The j listed and t auxiliary draws still unexposed at a given scale. -/
abbrev Rows (Ω : Type*) (j t : ℕ) := (Fin j → Ω) × (Fin t → Ω)

def rowWeight (w : Ω → ℝ) {j t : ℕ} (z : Rows Ω j t) :=
  (∏ a, w (z.1 a)) * (∏ a, w (z.2 a))

def rowPass (U D : Ω → Prop) {j t : ℕ} (z : Rows Ω j t) : Prop :=
  (∀ a, U (z.1 a)) ∧ (∀ a, D (z.2 a))

theorem mass_rows (w : Ω → ℝ) (U D : Ω → Prop) (j t : ℕ) :
    mass (rowWeight w (j := j) (t := t)) (rowPass U D) =
      mass w U ^ j * mass w D ^ t := by
  unfold rowWeight rowPass
  rw [← mass_repeated w U j, ← mass_repeated w D t]
  exact mass_pair (fun z : Fin j → Ω => ∏ i, w (z i)) (fun z : Fin t → Ω => ∏ i, w (z i))
    (fun z => ∀ i, U (z i)) (fun z => ∀ i, D (z i))

/-- Apply all scales at once, after conditioning on the selected rows.
The test probabilities at a candidate need not be ≤ p. Instead, at scale
h the upper test has probability at most b+p and the lower test at most
1-b. The result pays one p per unselected listed row, then retains the
common upper bound R on the weight passed to the coarser stage. -/
theorem candidates {H C : Type*} [Fintype H] [DecidableEq H]
    (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (S : Finset C)
    (U D : C → H → Ω → Prop) (b : C → H → ℝ) (p : H → ℝ)
    (j g M : H → ℕ) (i : ℕ) (R : ℝ)
    (hp : ∀ h, 0 < p h) (hb : ∀ c ∈ S, ∀ h, 0 ≤ b c h ∧ b c h ≤ 1)
    (hu : ∀ c ∈ S, ∀ h, mass w (U c h) ≤ b c h + p h)
    (hd : ∀ c ∈ S, ∀ h, mass w (D c h) ≤ 1 - b c h)
    (hg : ∀ h, g h ≤ M h)
    (hm : ∀ h, (j h : ℝ) / p h ≤ ((M h - g h : ℕ) : ℝ))
    (transfer : ∀ c ∈ S, (∏ h, (1 - b c h) ^ (i * M h)) ≤ R) :
    mass (joint (X := fun h => Rows Ω (j h) ((i + 1) * M h - g h)) (fun _ => rowWeight w))
        (fun z => ∃ c ∈ S, ∀ h, rowPass (U c h) (D c h) (z h))
      ≤ S.card * ((∏ h, p h ^ j h) * R) := by
  let X := fun h => Rows Ω (j h) ((i + 1) * M h - g h)
  let W : ∀ h, X h → ℝ := fun _ => rowWeight w
  let P := fun c (z : ∀ h, X h) => ∀ h, rowPass (U c h) (D c h) (z h)
  have hW (z) : 0 ≤ joint W z := prod_nonneg fun h _ =>
    mul_nonneg (prod_nonneg (fun _ _ => hw _)) (prod_nonneg (fun _ _ => hw _))
  refine (mass_union _ hW S P).trans ?_
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro c hc
  change mass (joint W) (fun z => ∀ h, rowPass (U c h) (D c h) (z h)) ≤ _
  rw [mass_joint]
  have nonneg (Q : Ω → Prop) : 0 ≤ mass w Q := by
    apply sum_nonneg
    intro x _
    split <;> simp [hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (transfer c hc)
    (prod_nonneg fun h _ => pow_nonneg (hp h).le _))
  rw [← prod_mul_distrib]
  apply prod_le_prod
  · intro h _
    unfold W X
    rw [mass_rows]
    exact mul_nonneg (pow_nonneg (nonneg _) _) (pow_nonneg (nonneg _) _)
  · intro h _
    unfold W X
    rw [mass_rows]
    obtain ⟨hb₁, hb₂⟩ := hb c hc h
    refine le_trans ?_ (one_scale (i := i) (hp h) hb₁ hb₂ (hg h) (hm h))
    exact mul_le_mul (pow_le_pow_left₀ (nonneg _) (hu c hc h) _)
      (pow_le_pow_left₀ (nonneg _) (hd c hc h) _) (pow_nonneg (nonneg _) _)
      (pow_nonneg (add_nonneg hb₁ (hp h).le) _)

end SmoothedSDP.Multi
