import SmoothedSDP.YUnion

/-!
# Grouping records for the matrix estimate

Enumerate only the nonempty classes of records. The cost of each group is
bounded by its number of records times their common conditional bound.
No disjointness of classes or groups is required.
-/

noncomputable section
namespace SmoothedSDP.Lattice

open Contact Matrix Finset

/-- Numbering a finite family by natural numbers preserves its total weight.
The construction works for an empty family, even if its index type is empty. -/
private theorem number_records {ι Ω : Type*} (J : Finset ι) (f : ι → Ω → Prop) (r : ι → ℝ) :
    ∃ (F : ℕ → Ω → Prop) (R : ℕ → ℝ),
      (∀ a ∈ J, ∃ j ∈ range J.card, F j = f a) ∧
      (∀ j ∈ range J.card, ∃ a ∈ J, F j = f a ∧ R j = r a) ∧
      (∑ j ∈ range J.card, R j) = ∑ a ∈ J, r a := by
  let E := J.equivFin
  let F (j : ℕ) := if h : j < J.card then f (E.symm ⟨j, h⟩).val else fun _ => False
  let R (j : ℕ) := if h : j < J.card then r (E.symm ⟨j, h⟩).val else 0
  have hF (j : Fin J.card) : F j.val = f (E.symm j).val := dif_pos j.isLt
  have hR (j : Fin J.card) : R j.val = r (E.symm j).val := dif_pos j.isLt
  refine ⟨F, R, ?_, ?_, ?_⟩
  · intro a ha
    refine ⟨(E ⟨a, ha⟩).val, mem_range.mpr (E ⟨a, ha⟩).isLt, ?_⟩
    rw [hF, Equiv.symm_apply_apply]
  · intro j hj
    let t : Fin J.card := ⟨j, mem_range.mp hj⟩
    exact ⟨(E.symm t).val, (E.symm t).property, hF t, hR t⟩
  · rw [← Fin.sum_univ_eq_sum_range, ← sum_coe_sort J r]
    exact Fintype.sum_equiv E.symm (fun j => R j.val) (fun a => r a.val) hR

variable {n m N ℓ e : ℕ} [NeZero n]
variable {A : Fin m → Matrix (Fin n) (Fin n) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
variable {hA : ∀ i, (A i).IsHermitian} {h₀ : A₀.IsHermitian} {b : Fin m → ℝ}
variable {dual : Bool} {ξ B : ℝ} {s u : ℕ} {α κ : Type*}

/-- A grouped cover with a common cost bound in each group suffices for
the matrix component of the probability estimate. -/
theorem matrix_tests_of_groups (w : Contacts hA h₀ b dual N ℓ)
    (I : Finset α) (L : α → Finset κ)
    (f : α → κ → ↥(badGrid hA h₀ b dual N ℓ) → Prop) (r size : α → ℝ)
    (hcover : ∀ U, selected (directions (w U)) ((2 : ℝ) ^ ℓ) ξ n N m (true, s, e, u) →
      ∃ i ∈ I, ∃ z ∈ L i, f i z U)
    (hsize : ∀ i ∈ I, ((L i).card : ℝ) ≤ size i)
    (hr : ∀ i ∈ I, 0 ≤ r i)
    (hrec : ∀ i ∈ I, ∀ z ∈ L i, (∃ U, f i z U) →
      ∃ Q : Matrix (Fin e) (Fin (triangleDim n)) ℤ, Function.Surjective Q.mulVec ∧
        height Q = Real.sqrt u ∧ (∀ U, f i z U → yContact w Q ξ s u U) ∧
        ∀ D, KernelBasis ((2 : ℝ) ^ ℓ) Q D → ∀ V,
          Grid.prob (secondDrawEvent (badGrid hA h₀ b dual N ℓ) (f i z) D V) ≤ r i)
    (hsum : let W := (2 : ℝ) ^ ℓ
            let a : Label := (true, s, e, u)
            2 * ((Real.exp (31 * (m : ℝ)) *
              (W ^ (-beta W a - 4 / 100)) ^ (m - (e + 1))) * ∑ i ∈ I, size i * r i) ≤
                (n : ℝ) ^ (B * e * m) * W ^ ((B * ξ - 3 / 100) * e * m)) :
    MatrixTests w ξ B s e u := by
  classical
  let K : Finset (Σ _ : α, κ) := I.sigma L
  let J := K.filter fun x => ∃ U, f x.1 x.2 U
  obtain ⟨F, R, hF, hR, heq⟩ := number_records J (fun x => f x.1 x.2) (fun x => r x.1)
  refine ⟨range J.card, F, R, ?_, ?_, ?_⟩
  · intro U hU
    obtain ⟨i, hi, z, hz, hf⟩ := hcover U hU
    obtain ⟨j, hj, he⟩ := hF ⟨i, z⟩ (mem_filter.mpr ⟨mem_sigma.mpr ⟨hi, hz⟩, U, hf⟩)
    exact ⟨j, hj, he.symm ▸ hf⟩
  · intro j hj
    obtain ⟨x, hx, hf, hr'⟩ := hR j hj
    obtain ⟨hx', hu⟩ := mem_filter.mp hx
    obtain ⟨hi, hz⟩ := mem_sigma.mp hx'
    rw [hf, hr']
    exact ⟨hr _ hi, hu, hrec _ hi _ hz hu⟩
  · have htotal : (∑ j ∈ range J.card, R j) ≤ ∑ i ∈ I, size i * r i := by
      calc
        _ = ∑ x ∈ J, r x.1 := heq
        _ ≤ ∑ x ∈ K, r x.1 := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ hx _ => hr _ (mem_sigma.mp hx).1)
        _ ≤ _ := by
          unfold K
          rw [sum_sigma]
          apply sum_le_sum
          intro i hi
          change (∑ _ ∈ L i, r i) ≤ size i * r i
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hsize i hi) (hr i hi)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htotal (by positivity))
      (by norm_num)).trans hsum

end SmoothedSDP.Lattice
