import SmoothedSDP.BoxFaces

/-!
# Euclidean coordinates on the bounded SDP faces

Each face fixes one coordinate. Reuse its slot for the free objective
variable w, so that the parameter space has no equality constraints.
The image of the feasible set under that coordinate is exactly the
set of values in the original face problem.
-/

noncomputable section
namespace SmoothedSDP

open Sign Matrix

variable {n m : ℕ}

/-- On a primal face the slot of the fixed coordinate stores w. -/
def primalFacePoint (f : PrimalFace m) (u : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ℝ :=
  if i = f.1 then (if f.2 then 1 else -1) else u i

def primalFaceDomain (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) : Set (EuclideanSpace ℝ (Fin m)) :=
  {u | |u f.1| ≤ 2 * D ∧ onPrimalFace f (primalFacePoint f u) ∧
    (pencil A (primalFacePoint f u) - u f.1 • 1).PosSemidef ∧ u f.1 ≤ -(primalFacePoint f u ⬝ᵥ b)}

/-- In the dual coordinates none denotes the slot for t. -/
def dualSlot (f : DualFace m) := f.map Prod.fst

def dualFacePoint (f : DualFace m) (u : EuclideanSpace ℝ (Option (Fin m))) :
    ℝ × (Fin m → ℝ) :=
  match f with
  | none => (1, fun i => u (some i))
  | some a => (u none, fun i => if i = a.1 then (if a.2 then 1 else -1) else u (some i))

def dualFaceDomain (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (f : DualFace m) : Set (EuclideanSpace ℝ (Option (Fin m))) :=
  {u | |u (dualSlot f)| ≤ 2 * D ∧ onDualFace f (dualFacePoint f u) ∧
    ((dualFacePoint f u).1 • B + pencil A (dualFacePoint f u).2 -
      u (dualSlot f) • 1).PosSemidef}

theorem primal_face_image (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (b : Fin m → ℝ)
    (D : ℝ) (f : PrimalFace m) :
    (fun u : EuclideanSpace ℝ (Fin m) => u f.1) '' primalFaceDomain A b D f =
      primalFaceValues A b D f := by
  ext w
  constructor
  · rintro ⟨u, ⟨hw, hx, hs⟩, rfl⟩
    exact ⟨hw, _, hx, hs⟩
  · rintro ⟨hw, x, hx, hs⟩
    let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Function.update x f.1 w)
    have hu : u f.1 = w := Function.update_self _ _ _
    have he : primalFacePoint f u = x := by
      funext i
      by_cases hi : i = f.1
      · rw [hi, primalFacePoint, if_pos rfl, hx.2]
      · rw [primalFacePoint, if_neg hi]
        exact Function.update_of_ne hi _ _
    refine ⟨u, ?_, hu⟩
    simp only [primalFaceDomain, Set.mem_setOf_eq, hu, he]
    exact ⟨hw, hx, hs⟩

private theorem dual_encode (f : DualFace m) (w : ℝ) (z : ℝ × (Fin m → ℝ))
    (hz : onDualFace f z) :
    ∃ u : EuclideanSpace ℝ (Option (Fin m)), u (dualSlot f) = w ∧ dualFacePoint f u = z := by
  cases f with
  | none =>
    refine ⟨WithLp.toLp 2 (fun i => i.elim w z.2), rfl, Prod.ext ?_ rfl⟩
    exact (show z.1 = 1 from hz.2.2.2).symm
  | some a =>
    let u : EuclideanSpace ℝ (Option (Fin m)) :=
      WithLp.toLp 2 (fun i => i.elim z.1 (Function.update z.2 a.1 w))
    refine ⟨u, Function.update_self _ _ _, Prod.ext rfl ?_⟩
    funext i
    simp only [dualFacePoint]
    by_cases hi : i = a.1
    · rw [hi, if_pos rfl]
      exact (show z.2 a.1 = if a.2 then 1 else -1 from hz.2.2.2).symm
    · rw [if_neg hi]
      exact Function.update_of_ne hi _ _

theorem dual_face_image (A : Fin m → Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (D : ℝ) (f : DualFace m) :
    (fun u : EuclideanSpace ℝ (Option (Fin m)) => u (dualSlot f)) '' dualFaceDomain A B D f =
      dualFaceValues A B D f := by
  ext w
  constructor
  · rintro ⟨u, ⟨hw, hz, hs⟩, rfl⟩
    exact ⟨hw, _, hz, hs⟩
  · rintro ⟨hw, z, hz, hs⟩
    obtain ⟨u, hu, he⟩ := dual_encode f w z hz
    refine ⟨u, ?_, hu⟩
    simp only [dualFaceDomain, Set.mem_setOf_eq, hu, he]
    exact ⟨hw, hz, hs⟩

end SmoothedSDP
