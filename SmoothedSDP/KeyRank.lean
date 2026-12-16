import SmoothedSDP.NatBits
import SmoothedSDP.ReadRational

/-! Encode finite keys as positive integers with a terminal high bit. -/
namespace SmoothedSDP.Uniform
open Tape

def rankKey {J : Type} [Code J] (j : J) : ℚ := Bits.val (word j ++ [true])

private theorem raw_marked (w : W) : Bits.raw (Bits.val (w ++ [true])) = w ++ [true] := by
  have h := Bits.pad (w ++ [true])
  generalize (w ++ [true]).length - (Bits.val (w ++ [true])).size = k at h
  cases k with
  | zero => simpa using h
  | succ k =>
    have he := congrArg List.reverse h
    simp only [List.reverse_append, List.reverse_replicate] at he
    simp [List.replicate_succ] at he

theorem rankKey_injective {J : Type} [Code J] : Function.Injective (rankKey (J := J)) := by
  intro i j h
  have he : Bits.val (word i ++ [true]) = Bits.val (word j ++ [true]) :=
    Nat.cast_injective (R := ℚ) h
  have hd := congrArg Bits.raw he
  rw [raw_marked, raw_marked] at hd
  exact Code.inj (List.append_cancel_right hd)

theorem Key.rank {α : Type} {c : Ctx α} {J : α → Type} [∀ a, Code (J a)]
    {i : ∀ a, J a} [Closure] [Basic] (hi : Key c i) :
    Q c (fun a => rankKey (i a)) := by
  have hw : Fast c (fun a => word (i a) ++ [true]) :=
    Fast.binary (u := fun a => word (i a)) (v := fun _ => [true]) Words.append hi
      (Fast.const c [true])
  exact Words.castNatural (n := fun a => Bits.val (word (i a) ++ [true]))
    (Fast.unary (v := fun a => word (i a) ++ [true]) Bits.normalize hw)

end SmoothedSDP.Uniform
