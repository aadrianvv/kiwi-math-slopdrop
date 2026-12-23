import KiwiLean.R200.Rank

namespace KiwiLean.R200

variable {α β : Type*}

noncomputable def mapWeight [Fintype α] [Fintype β] (μ : FinLaw α) (f : α → β) (b : β) : ℝ := by
  classical
  exact ∑ a, if f a = b then μ.weight a else 0

noncomputable def mapLaw [Fintype α] [Fintype β] (μ : FinLaw α) (f : α → β) : FinLaw β := by
  classical
  refine ⟨mapWeight μ f, ?_, ?_⟩
  · intro b
    apply Finset.sum_nonneg
    intro a _
    split
    · exact μ.nonneg a
    · exact le_rfl
  · unfold mapWeight
    rw [Finset.sum_comm]
    simp [μ.sum_eq_one]

theorem expectation_mapLaw [Fintype α] [Fintype β] (μ : FinLaw α) (f : α → β) (g : β → ℝ) :
    expectation (mapLaw μ f) g = expectation μ (fun a => g (f a)) := by
  classical
  unfold expectation mapLaw mapWeight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp

noncomputable def productLaw [Fintype α] [Fintype β] (μ : FinLaw α) (ν : FinLaw β) :
    FinLaw (α × β) where
  weight x := μ.weight x.1 * ν.weight x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    simp [μ.sum_eq_one, ν.sum_eq_one]

theorem expectation_congr [Fintype α] (μ : FinLaw α) {f g : α → ℝ}
    (h : ∀ a, f a = g a) : expectation μ f = expectation μ g := by
  unfold expectation
  simp_rw [h]

theorem expectation_productLaw_left [Fintype α] [Fintype β] (μ : FinLaw α) (ν : FinLaw β)
    (f : α → β → ℝ) :
    expectation (productLaw μ ν) (fun x => f x.1 x.2) =
      expectation μ (fun a => expectation ν (fun b => f a b)) := by
  unfold expectation productLaw
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem pairExpectation_eq_expectation_product [Fintype α] (μ : FinLaw α) (f : α → α → ℝ) :
    pairExpectation μ f = expectation (productLaw μ μ) (fun x => f x.1 x.2) := by
  unfold pairExpectation expectation productLaw
  rw [Fintype.sum_prod_type]

theorem pairExpectation_mapLaw [Fintype α] [Fintype β] (μ : FinLaw α) (f : α → β)
    (g : β → β → ℝ) :
    pairExpectation (mapLaw μ f) g = pairExpectation μ (fun a b => g (f a) (f b)) := by
  rw [pairExpectation_eq_expectation_product, pairExpectation_eq_expectation_product]
  rw [expectation_productLaw_left (mapLaw μ f) (mapLaw μ f) g]
  rw [expectation_productLaw_left μ μ (fun a b => g (f a) (f b))]
  rw [expectation_mapLaw μ f (fun x => expectation (mapLaw μ f) (fun y => g x y))]
  apply expectation_congr
  intro a
  exact expectation_mapLaw μ f (fun y => g (f a) y)

noncomputable def uniformLaw (α : Type*) [Fintype α] [Nonempty α] : FinLaw α where
  weight _ := 1 / (Fintype.card α : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp [Finset.sum_const, nsmul_eq_mul, h]

theorem expectation_uniformLaw (α : Type*) [Fintype α] [Nonempty α] (f : α → ℝ) :
    expectation (uniformLaw α) f = uniformAvg f := by
  unfold expectation uniformLaw uniformAvg
  simp only [div_eq_mul_inv]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem pairExpectation_uniformLaw (α : Type*) [Fintype α] [Nonempty α] (f : α → α → ℝ) :
    pairExpectation (uniformLaw α) f = uniformAvg (fun x : α × α => f x.1 x.2) := by
  have hA : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pairExpectation_eq_expectation_product]
  rw [← expectation_uniformLaw (α × α) (fun x => f x.1 x.2)]
  unfold expectation productLaw uniformLaw
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fintype.card_prod]
  push_cast
  field_simp

end KiwiLean.R200
