import SmoothedSDP.UniformCode
import SmoothedSDP.WeakRational

/-! The word for a weak SDP call includes both radii and the rational center. -/

namespace SmoothedSDP.Uniform
open Tape

variable {I J : Type} [Code I] [Code J]

def slice (S : Weak.Slice I J) : W :=
  pack [mat S.center, table (fun i => mat (S.lhs i)), table (fun i => Binary.rational (S.rhs i)),
    mat S.objective, Binary.rational S.inner, Binary.rational S.outer]

end SmoothedSDP.Uniform
