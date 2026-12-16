import SmoothedSDP.VectorRow
import SmoothedSDP.MatrixRow

/-!
# The entire low-profile event

We allow every normalized contact, including different choices on the
same input. We may choose one low-profile contact whenever possible.
Neither a cross inequality nor a probability hypothesis is used in the sum.
-/

noncomputable section
namespace SmoothedSDP
open Contact Lattice Matrix Finset

variable {n m N ℓ K : ℕ} [NeZero n] [NeZero m]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {sufficient : ℝ → ℝ}

/-- The event includes a draw whenever at least one admissible contact has
a low profile in either direction. -/
def lowGrid (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian)
    (b : Fin m → ℝ) (dual : Bool) (N ℓ : ℕ) (ξ : ℝ) : Finset (Perturbation n m ℓ) :=
  part (badGrid hA h₀ b dual N ℓ) fun U =>
    ∃ c : Witness (perturbed A U.val) A₀ b (contactScale N) (contactRadius n N),
      ¬ high (directions c) ((2 : ℝ)^ℓ) ξ n N m

omit [NeZero m] in
private theorem select_low (w : Contacts hA h₀ b dual N ℓ) (ξ : ℝ) :
    ∃ w' : Contacts hA h₀ b dual N ℓ,
      ∀ U ∈ lowGrid hA h₀ b dual N ℓ ξ, ∃ V, V.val = U ∧
        ¬ high (directions (w' V)) ((2 : ℝ)^ℓ) ξ n N m := by
  classical
  let G := badGrid hA h₀ b dual N ℓ
  let P (U : ↥G) (c : Witness (perturbed A U.val) A₀ b (contactScale N) (contactRadius n N)) :=
    ¬ high (directions c) ((2 : ℝ)^ℓ) ξ n N m
  have hex (U : ↥G) : ∃ c, (∃ d, P U d) → P U c := by
    by_cases h : ∃ d, P U d
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨w U, fun hd => (h hd).elim⟩
  choose w' hw using hex
  refine ⟨w', ?_⟩
  intro U hU
  obtain ⟨V,hV,rfl⟩ := mem_image.mp hU
  exact ⟨V,rfl,hw V (mem_filter.mp hV).2⟩

theorem low_profile_sum (w₀ : Contacts hA h₀ b dual N ℓ)
    (t : Thresholds B K sufficient) (hB : 200000 ≤ B)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, |A₀ i j| ≤ (2 : ℝ) ^ N)
    (hfixed : ∀ i j k, |A i j k| ≤ (2 : ℝ) ^ N)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ) :
    prob (lowGrid hA h₀ b dual N ℓ t.ξ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ * m) / 360) := by
  classical
  obtain ⟨hn,hm,hmn,hW⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  have hw := matrix_width hn hW
  have h₂ := reverse_base hn hw
  have h₁ := one_lt_two.trans_le h₂
  have hsmall : t.ξ ≤ 1 := by linarith [t.small]
  obtain ⟨w,hsel⟩ := select_low w₀ t.ξ
  let W := (2 : ℝ) ^ ℓ
  let I := labels n m W t.ξ
  let F := fun a : Label => part (badGrid hA h₀ b dual N ℓ)
    (fun U => selected (directions (w U)) W t.ξ n N m a)
  have hcover : lowGrid hA h₀ b dual N ℓ t.ξ ⊆ ∅ ∪ I.biUnion F := by
    intro U hU
    obtain ⟨V,rfl,hV⟩ := hsel U hU
    obtain ⟨a,ha,hs⟩ := (classify (N := N) (directions (w V)) (by omega) (by omega)
      hmn (widths_le hmn) t.pos hsmall h₁ (directions_norm (w V))).resolve_left hV
    exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_part V hs⟩)
  have hrow (a : Label) : prob (F a) ≤
      (n : ℝ) ^ (B * a.2.2.1 * m) * W ^ ((B * t.ξ - 3 / 100) * a.2.2.1 * m) := by
    rcases a with ⟨_|_,s,e,u⟩
    · exact (fixed_vector w s e u hn hm hdim hnN hmN hℓ hbase hfixed hw t.small hB).bound
        (by omega) hmn h₁ (by linarith)
    · exact matrix_row w s e u hn hm hmn hnN hmN hℓ hbase hfixed hW t.pos.le t.small (by linarith)
  refine (prob_union_bound hcover).trans ?_
  rw [show prob (∅ : Finset (Perturbation n m ℓ)) = 0 by simp [prob], zero_add]
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty]
    positivity
  obtain ⟨a,ha,hmax⟩ := I.exists_max_image (fun j => prob (F j)) hne
  have he := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_product.mp ha).2).2).1).1
  have hcard : (I.card : ℝ) ≤ (n : ℝ)^B * W ^ (2 * t.ξ * m) :=
    label_bound (by omega) h₁ (by linarith)
  refine (I.sum_le_card_nsmul _ _ hmax).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul hcard (hrow a) (by unfold prob; positivity)
    (by unfold W; positivity)).trans ?_
  exact grouped_row_le (by exact_mod_cast (show 2 ≤ n by omega)) h₂
    (by exact_mod_cast (show 1 ≤ m by omega)) (by exact_mod_cast he) (by linarith)
    t.pos t.tiny t.absorb hgrid

/-- The sum over both low-profile cases, without any assumption on
contacts, shifts, solver behavior, or a probability estimate. -/
theorem low_profile_tail (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)
    (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ) :
    prob (lowGrid hA h₀ b dual N ℓ t.ξ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ * m) / 360) := by
  obtain ⟨w,_,_⟩ := make_contacts hA h₀ b
    (ContactData.of_rational hA h₀ b dual hnN hmN hℓ hbase hfixed hb hp hd)
  exact low_profile_sum w t hB hdim hnN hmN hℓ (fun i j => (hbase i j).abs_le)
    (fun i j k => (hfixed i j k).abs_le) hcut hgrid

/-- Only the exceptional draws on which every contact has both profiles
high need a separate bound. The two sets are disjoint. -/
theorem proposition2_residual (hA : ∀ i, (A i).IsHermitian) (h₀ : A₀.IsHermitian) (b : Fin m → ℝ)
    (t : Thresholds B K sufficient) (hB : 200000 ≤ B) (dual : Bool)
    (hdim : m < n * (n + 1) / 2) (hnN : n ≤ N) (hmN : m ≤ N) (hℓ : ℓ ≤ N)
    (hbase : ∀ i j, BoundedRational N (A₀ i j))
    (hfixed : ∀ i j k, BoundedRational N (A i j k))
    (hb : ∀ i, BoundedRational N (b i))
    (hp : dual = false → b ≠ 0) (hd : dual = true → ¬ A₀.PosSemidef)
    (hcut : t.m₀ ≤ m) (hgrid : (n : ℝ) ^ t.C₀ ≤ (2 : ℝ) ^ ℓ)
    (hrest : prob (badGrid hA h₀ b dual N ℓ \ lowGrid hA h₀ b dual N ℓ t.ξ) ≤
      ((2 : ℝ) ^ ℓ) ^ (-(t.ξ * m) / 360)) :
    prob (badGrid hA h₀ b dual N ℓ) ≤ ((2 : ℝ) ^ ℓ) ^ (-(t.ξ / 720 * m)) := by
  have hlow := low_profile_tail hA h₀ b t hB dual hdim hnN hmN hℓ hbase hfixed hb hp hd hcut hgrid
  obtain ⟨hn,_,_,hw⟩ := t.matrix_range (by linarith) hdim hcut hgrid
  have h₂ := reverse_base hn (matrix_width hn hw)
  refine le_trans ?_ ((add_le_add hrest hlow).trans (two_tails_le h₂
    (t.large.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hcut) t.pos.le))))
  let S := badGrid hA h₀ b dual N ℓ
  let T := lowGrid hA h₀ b dual N ℓ t.ξ
  have hs : S ⊆ (S \ T) ∪ T := by
    intro U hu
    by_cases h : U ∈ T
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hu,h⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  unfold prob
  rw [← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end SmoothedSDP
