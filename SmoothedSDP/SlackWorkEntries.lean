import SmoothedSDP.SlackWorkProgram

/-! Uniform formulas for the free coordinates, box and matrix slacks. -/

namespace SmoothedSDP.Weak
open Matrix Finset

variable {n m : ℕ}

def scaleOps (n m : ℕ) := 3 * (m + (n * n + m * (n * n))) + 20
def evalOps (n m : ℕ) := (scaleOps n m + 1 + 1 + 1) * m + 5 * scaleOps n m + 10

theorem scale_program (n m : ℕ) :
    Program (scaleOps n m - 8) (fun d : Data n m => faceD d.A d.b d.X) := by
  let g : Fin m ⊕ (Fin n × Fin n) ⊕ (Fin m × Fin n × Fin n) → Data n m → ℚ
    | .inl i, d => |d.b i|
    | .inr (.inl (i,j)), d => |d.A i j|
    | .inr (.inr (l,i,j)), d => |d.X l i j|
  have hg : ∀ i, Program 2 (g i) := by
    rintro (i|⟨i,j⟩|⟨l,i,j⟩)
    · exact (Program.b i).abs
    · exact (Program.a i j).abs
    · exact (Program.x l i j).abs
  have hC := Program.scan hg
  have he (d : Data n m) :
      (insert (1 : ℚ) (univ.image fun i => g i d)).max' ⟨1, mem_insert_self _ _⟩ =
        faceC d.A d.b d.X := by
    change _ = (insert (1 : ℚ) ((univ.image fun i => |d.b i|) ∪
      (univ.image fun p : Fin n × Fin n => |d.A p.1 p.2|) ∪
      (univ.image fun p : Fin m × Fin n × Fin n => |d.X p.1 p.2.1 p.2.2|))).max'
        ⟨1, mem_insert_self _ _⟩
    congr 1
    ext q
    simp [Sum.exists, g]
  simp only [he, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hC
  have hn : Program 1 (fun _ : Data n m => (n : ℚ)) := by
    apply Program.lit
    rw [Rat.cast_natCast]
    exact .nat _ ((by omega : n ≤ n + m + 3).trans Nat.lt_two_pow_self.le)
  have hm : Program 1 (fun _ : Data n m => (m : ℚ)) := by
    apply Program.lit
    rw [Rat.cast_natCast]
    exact .nat _ ((by omega : m ≤ n + m + 3).trans Nat.lt_two_pow_self.le)
  have h4 : Program 1 (fun _ : Data n m => 4) := by
    apply Program.lit
    exact ⟨4, 1, by decide, Nat.one_le_two_pow, by
      rw [abs_of_pos (by decide : (0:ℤ) < 4)]
      exact (show (4:ℤ) ≤ 2 ^ 2 by decide).trans (pow_le_pow_right₀ (by decide) (by omega)),
      by norm_num⟩
  exact (((h4.mul hn).mul (hm.add .one)).mul hC).mono (by unfold scaleOps; omega)

private theorem hcoord (n m) : 10 ≤ scaleOps n m := by unfold scaleOps; omega
private theorem heval (n m) : 10 ≤ evalOps n m := by unfold evalOps; omega

theorem center_program (n m : ℕ) :
    Program (scaleOps n m) (fun d : Data n m => -3 * faceD d.A d.b d.X / 2) := by
  have h3 : Program 1 (fun _ : Data n m => 3) :=
    .lit _ (by push_cast; exact BoundedRational.three.mono (by omega))
  simp only [div_eq_mul_inv]
  have hh : Program 1 (fun _ : Data n m => (2:ℚ)⁻¹) := by
    simpa only [one_div] using (Program.half (n := n) (m := m))
  exact ((h3.neg.mul (scale_program n m)).mul hh).mono (by have := hcoord n m; omega)

private theorem one_entry (i j : Fin n) :
    Program 1 (fun _ : Data n m => (1 : Matrix (Fin n) (Fin n) ℚ) i j) := by
  by_cases h : i = j
  · simp only [Matrix.one_apply, if_pos h]; exact .one
  · simp only [Matrix.one_apply, if_neg h]; exact .zero

private theorem sign_program (b : Bool) :
    Program (scaleOps n m) (fun _ : Data n m => if b then 1 else -1) := by
  have := hcoord n m
  cases b
  · exact Program.one.neg.mono (by omega)
  · exact Program.one.mono (by omega)

private theorem block_program {J : Type} [DecidableEq J]
    (T : Data n m → Matrix (Fin n) (Fin n) ℚ) (s : Data n m → J → ℚ)
    (hT : ∀ i j, Program (evalOps n m) (fun d => T d i j))
    (hs : ∀ i, Program (evalOps n m) (fun d => s d i)) :
    ∀ i j, Program (evalOps n m) (fun d => fromBlocks (T d) 0 0 (diagonal (s d)) i j) := by
  have := heval n m
  rintro (i|i) (j|j)
  · exact hT _ _
  · exact Program.zero.mono (by omega)
  · exact Program.zero.mono (by omega)
  · by_cases h : i = j
    · subst j; simp only [fromBlocks_apply₂₂, diagonal_apply_eq]; exact hs i
    · simp only [fromBlocks_apply₂₂, diagonal_apply, if_neg h]
      exact Program.zero.mono (by omega)

theorem primal_program (f : PrimalFace m) (u : Data n m → Fin m → ℚ)
    (hu : ∀ i, Program (scaleOps n m) (fun d => u d i)) :
    ∀ i j, Program (evalOps n m) (fun d => primalSlackRat d.A d.b d.X f (u d) i j) := by
  let x (d : Data n m) (i : Fin m) := if i = f.1 then (if f.2 then 1 else -1) else u d i
  let R (d : Data n m) (i : Fin m) := if i = f.1 then 2 * faceD d.A d.b d.X else 1
  have hc := hcoord n m
  have hx (i) : Program (scaleOps n m) (fun d => x d i) := by
    by_cases h : i = f.1
    · simp only [x, if_pos h]; exact sign_program _
    · simp only [x, if_neg h]; exact hu _
  have hR (i) : Program (scaleOps n m) (fun d => R d i) := by
    by_cases h : i = f.1
    · simp only [R, if_pos h]; exact (Program.two.mul (scale_program n m)).mono (by omega)
    · simp only [R, if_neg h]; exact Program.one.mono (by omega)
  refine block_program (fun d => (∑ l, x d l • d.X l) - u d f.1 • 1)
    (fun d (r : Option (Fin m × Bool)) => r.elim (-(x d ⬝ᵥ d.b) - u d f.1) fun k =>
      if k.2 then R d k.1 - u d k.1 else u d k.1 - -(R d k.1)) ?_ ?_
  · intro i j
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have h := Program.sum (fun l => (hx l).mul (Program.x l i j))
    rw [Fintype.card_fin] at h
    exact (h.sub ((hu _).mul (one_entry i j))).mono (by unfold evalOps; omega)
  · rintro (_ | ⟨i,t⟩)
    · have h := Program.sum (fun l => (hx l).mul (Program.b l))
      rw [Fintype.card_fin] at h
      exact (h.neg.sub (hu _)).mono (by unfold evalOps; omega)
    · cases t
      · exact ((hu i).sub (hR i).neg).mono (by unfold evalOps; omega)
      · exact ((hR i).sub (hu i)).mono (by unfold evalOps; omega)



theorem dual_program (f : DualFace m) (u : Data n m → Option (Fin m) → ℚ)
    (hu : ∀ i, Program (scaleOps n m) (fun d => u d i)) :
    ∀ i j, Program (evalOps n m) (fun d => dualSlackRat d.A d.b d.X f (u d) i j) := by
  let z (d : Data n m) : ℚ × (Fin m → ℚ) := match f with
    | none => (1, fun i => u d (some i))
    | some a => (u d none, fun i => if i = a.1 then (if a.2 then 1 else -1) else u d (some i))
  let I (d : Data n m) (i : Option (Fin m)) : ℚ × ℚ :=
    if i = dualSlot f then (-(2 * faceD d.A d.b d.X), 2 * faceD d.A d.b d.X)
    else i.elim (0, 1) (fun _ => (-1, 1))
  have hc := hcoord n m
  have ht : Program (scaleOps n m) (fun d => (z d).1) := by
    cases f
    · exact Program.one.mono (by omega)
    · exact hu _
  have hx (i) : Program (scaleOps n m) (fun d => (z d).2 i) := by
    cases f with
    | none => exact hu _
    | some a =>
      by_cases h : i = a.1
      · simp only [z, if_pos h]; exact sign_program _
      · simp only [z, if_neg h]; exact hu _
  have hI (i) : Program (scaleOps n m) (fun d => (I d i).1) ∧
      Program (scaleOps n m) (fun d => (I d i).2) := by
    by_cases h : i = dualSlot f
    · simp only [I, if_pos h]
      have h' := Program.two.mul (scale_program n m)
      exact ⟨h'.neg.mono (by omega), h'.mono (by omega)⟩
    · simp only [I, if_neg h]
      cases i
      · exact ⟨Program.zero.mono (by omega), Program.one.mono (by omega)⟩
      · exact ⟨Program.one.neg.mono (by omega), Program.one.mono (by omega)⟩
  refine block_program (fun d => (z d).1 • d.A + (∑ l, (z d).2 l • d.X l) -
      u d (dualSlot f) • 1)
    (fun d (r : Option (Fin m) × Bool) =>
      if r.2 then (I d r.1).2 - u d r.1 else u d r.1 - (I d r.1).1) ?_ ?_
  · intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    have h := Program.sum (fun l => (hx l).mul (Program.x l i j))
    rw [Fintype.card_fin] at h
    exact (((ht.mul (Program.a i j)).add h).sub ((hu _).mul (one_entry i j))).mono
      (by unfold evalOps; omega)
  · rintro ⟨i,t⟩
    cases t
    · exact ((hu i).sub (hI i).1).mono (by unfold evalOps; omega)
    · exact ((hI i).2.sub (hu i)).mono (by unfold evalOps; omega)

end SmoothedSDP.Weak
