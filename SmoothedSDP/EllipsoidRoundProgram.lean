import SmoothedSDP.EllipsoidRoundBounds
import SmoothedSDP.RationalParts
import SmoothedSDP.NatBits
import SmoothedSDP.UniformSliceMatrix

/-! Binary programs for dyadic normalization and truncation. -/
namespace SmoothedSDP.Ellipsoid
open Uniform

variable {α : Type} {c : Ctx α} {p : α → ℕ} {q : α → ℚ}
  [Closure] [Basic]

theorem power_ready (hp : N c p) : Q c (fun a => (2 : ℚ) ^ p a) := by
  have h := Q.prod hp.fin (fun _ _ => (2 : ℚ)) fun _ _ _ _ => Q.const _ _
  exact h.congr fun a => by simp

variable [NatOps]

/-- The original unary length is enough padding to decode the halved length. -/
private theorem half_ready (hp : N c p) : N c (fun a => p a / 2) := by
  have hb : BN c p := (SignedParts.numerator hp.rat).abs.congr fun a => by simp
  have hh := hb.div (BN.literal c 2)
  have hw : Fast c (fun a => Binary.natural (p a / 2) ++ Binary.unary (p a)) :=
    Fast.binary (u := fun a => Binary.natural (p a / 2)) (v := fun a => Binary.unary (p a))
      Words.append hh hp
  apply Fast.apply Words.Natural.read hw
  intro a
  exact ⟨p a / 2, Binary.unary (p a), rfl, by simp [Binary.unary]; omega, rfl⟩

theorem scale_ready (hq : Q c q) : Q c (fun a => scale (q a)) := by
  have hn : N c (fun a => (q a).num.natAbs.size) :=
    Fast.unary (v := fun a => (q a).num.natAbs) Bits.count (SignedParts.numerator hq).abs
  have hd : N c (fun a => (q a).den.size) :=
    Fast.unary (v := fun a => (q a).den) Bits.count (SignedParts.denominator hq)
  exact (power_ready (half_ready hd)).div ((Q.const c 2).mul (power_ready (half_ready hn)))

theorem trunc_ready (hq : Q c q) : Q c (fun a => (trunc (q a) : ℚ)) := by
  have hn := SignedParts.numerator hq
  have hh := hn.abs.div (SignedParts.denominator hq)
  have ht := Words.castNatural (n := fun a => (q a).num.natAbs / (q a).den) hh
  refine (Q.select (b := fun a => decide ((q a).num < 0)) hn.sign ht.neg ht).congr ?_
  intro a
  simp only [trunc, decide_eq_true_eq]
  split <;> simp only [Int.cast_neg, Int.cast_natCast]

theorem round_ready (hp : N c p) (hq : Q c q) :
    Q c (fun a => round (p a) (q a)) :=
  (trunc_ready (hq.mul (power_ready hp))).div (power_ready hp)

end SmoothedSDP.Ellipsoid
