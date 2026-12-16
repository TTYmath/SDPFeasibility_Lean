import SmoothedSDP.Lemma6
import SmoothedSDP.YUnion

/-!
# Applying Lemma 6 to the selected matrix contacts

The projected contact determines the pivot block. The conditions on a
class refer to Y and that block, without the auxiliary approximation
coordinates or the list used to count the class.
-/

noncomputable section
namespace SmoothedSDP.Lattice
open Contact Matrix Real Finset
variable {n m N ℓ s e u : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ : ℝ} {w : Contacts hA h₀ b dual N ℓ}

def inClass (w : Contacts hA h₀ b dual N ℓ) (ξ : ℝ) (s u : ℕ)
    (k : BandShape n m) (z : MatrixRecord n e) (U : ↥(badGrid hA h₀ b dual N ℓ)) : Prop :=
  selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true, s, e, u) ∧
    PivotClass N s (sqrt u) (w U).Y k z

theorem inClass.contact {k : BandShape n m} {z : MatrixRecord n e}
    {U : ↥(badGrid hA h₀ b dual N ℓ)} (h : inClass w ξ s u k z U) :
    yContact w z.2 ξ s u U := by
  obtain ⟨hsel,_,_,v₀,hp,_⟩ := h
  exact ⟨hsel, (coefficientDist_le_iff _ _ (labelRadius_pos N s).le).mpr
    ⟨v₀,hp.mem,hp.error⟩⟩

theorem matrix_parameters {U : ↥(badGrid hA h₀ b dual N ℓ)}
    (hs : selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true, s, e, u))
    (hn : 3 ≤ n) (hm : 2 ≤ m) (hmn : m ≤ n ^ 2) (hnN : n ≤ N) (hℓ : ℓ ≤ N)
    (hw : (n : ℝ) ^ 1000 ≤ (2 : ℝ) ^ ℓ) (hx : 0 ≤ ξ) (hx' : ξ ≤ 1 / 1000) :
    LabelParameters n m (triangleDim n) e N s ((2 : ℝ) ^ ℓ) ξ
      (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (sqrt u) ∧ 1 ≤ e := by
  obtain ⟨_,ha,_,he,hl,hb,_,⟨Q,hQ,hd⟩,_⟩ := hs
  have hlow : 3 / 100 * (e : ℝ) ≤ beta ((2 : ℝ) ^ ℓ) (true, s, e, u) := hl
  have hhigh : beta ((2 : ℝ) ^ ℓ) (true, s, e, u) < ξ * m := hb
  have hx₁ := mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α := ℝ) m)
  have hem : (e : ℝ) ≤ m := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb' : beta ((2 : ℝ) ^ ℓ) (true, s, e, u) ≤ (m : ℝ) :=
    hhigh.le.trans (mul_le_of_le_one_left (by positivity) (by linarith))
  exact ⟨⟨hn,hnN,widths_le hmn true,hm,hmn,by exact_mod_cast hem,ha,hw,
    pow_le_pow_right₀ (by norm_num) hℓ,hx,(one_le_height hQ.1).trans_eq hd,rfl,hb.le,
    hb'.trans (by exact_mod_cast hmn)⟩,he⟩

theorem contact_catalogue (w : Contacts hA h₀ b dual N ℓ)
    (d : LabelParameters n m (triangleDim n) e N s ((2 : ℝ) ^ ℓ) ξ
      (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (sqrt u)) :
    ∃ L : BandShape n m → Finset (MatrixRecord n e),
      (∀ k, ((L k).card : ℝ) ≤ k.classBound e ((2 : ℝ) ^ ℓ) ξ
        (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (sqrt u)) ∧
      ∀ U, selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true, s, e, u) →
        ∃ k, ∃ z ∈ L k, inClass w ξ s u k z U := by
  obtain ⟨L,hl,hcov⟩ := lemma6 d
  refine ⟨L,hl,?_⟩
  intro U hu
  have hs := hu
  obtain ⟨_,_,_,_,_,_,hopt,⟨Q,hQ,hd⟩,_,hboth⟩ := hs
  have hel : Eligible m N s ((2 : ℝ) ^ ℓ) ξ
      (beta ((2 : ℝ) ^ ℓ) (true, s, e, u)) (sqrt u) (w U).Y Q :=
    ⟨(w U).psd_Y, (w U).diag,hQ,hd,hopt,hboth true⟩
  obtain ⟨k,z,hz,_,hc⟩ := hcov _ _ hel
  exact ⟨k,z,hz,hu,hc⟩

end SmoothedSDP.Lattice
