import SmoothedSDP.UniformFront
import SmoothedSDP.UniformClosure
import SmoothedSDP.MachineTheorem

/-! The common domain of both phases is all ordinary rational inputs with
symmetric data, n at least two and m positive. In particular there is no
sampling promise or upper bound on m in the implementation theorem. -/
noncomputable section
namespace SmoothedSDP.Uniform
open Tape Work

structure Instance where
  n : ℕ
  m : ℕ
  A : Matrix (Fin n) (Fin n) ℚ
  b : Fin m → ℚ
  X : RatTuple n m
  hn : 2 ≤ n
  hm : 1 ≤ m
  hX : ∀ i, (realTuple X i).IsHermitian
  h₀ : (A.map (Rat.cast : ℚ → ℝ)).IsHermitian

namespace Instance

instance (a : Instance) : NeZero a.n := ⟨by have := a.hn; omega⟩
instance (a : Instance) : NeZero a.m := ⟨by have := a.hm; omega⟩

def code (a : Instance) := Binary.encode a.A a.b a.X
def size (a : Instance) := denseSize a.A a.b a.X

theorem size_ge (a : Instance) : 2 ≤ a.size :=
  (dense_dims a.A a.b a.X (NeZero.pos a.n) a.hm).1

theorem code_length (a : Instance) : a.code.length = a.size :=
  Binary.encode_length _ _ _

def context (budget : Instance → ℕ) (h : ∀ a, a.size ≤ budget a) : Ctx Instance where
  input := code
  size := budget
  two a := a.size_ge.trans (h a)
  bound := ⟨1,fun a => by rw [pow_one,code_length]; exact h a⟩

variable {h : ℕ} (R : Responses h) (dual : Bool) (a : Instance)

def frontTime := (front R.full a.A a.b a.X dual).2
def backTime := (back R.full a.A a.b a.X dual).2

theorem front_le : a.size ≤ a.frontTime R dual := by
  have hx := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (a.size + requestBits a.size)
  simp only [frontTime,front, size] at *
  split <;> simp only <;> omega

theorem back_le : a.size ≤ a.backTime R dual := by
  have hx := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (2 * a.size)
  rw [backTime,back_spec]
  simp only [exactWork,size] at *
  omega

theorem pk_le (hh : 1 ≤ h) : a.n ^ min (2 * a.m) (a.n ^ 2) ≤ a.backTime R false := by
  have hn : 0 < a.n := NeZero.pos _
  have hm := a.hm
  rw [backTime,back_spec]
  change _ ≤ (2 * a.size)^2 + PK.fullCost h (primalSystem a.b a.X)
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold PK.fullCost PK.fullOps
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by positivity))
  exact Nat.pow_le_pow_right hn (Nat.le_mul_of_pos_left _ hh)

theorem qe_le : a.n ^ a.m ≤ a.backTime R true := by
  have hn : 0 < a.n := NeZero.pos _
  let F := QE.readout (QE.run R.full.arith a.A a.b a.X).1
  have hd := (QE.sized_input F).1
  rw [backTime,back_spec]
  change _ ≤ (2 * a.size)^2 + ((QE.run R.full.arith a.A a.b a.X).2 + QE.fullCost h F)
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Nat.le_add_left _ _)
  unfold QE.fullCost QE.fullOps
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
  exact Nat.pow_le_pow_right hn (Nat.le_succ _)

def frontCtx := context (fun a => a.frontTime R dual) (front_le R dual)
def backCtx := context (fun a => a.backTime R dual) (back_le R dual)

end Instance
end SmoothedSDP.Uniform
