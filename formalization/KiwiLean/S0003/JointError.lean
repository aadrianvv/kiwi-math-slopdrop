import KiwiLean.S0003.Truncation

/-! Uniform comparison of exact representative probabilities with
products of zero-cell probabilities, including both truncation errors. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory

lemma product_error {α : Type*} (s : Finset α) {f g : α → ℝ} {e : ℝ}
    (hf : ∀ i ∈ s, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i ∈ s, g i ∈ Icc (0:ℝ) 1)
    (diff : ∀ i ∈ s, |f i - g i| ≤ e) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have sub : s ⊆ insert a s := Finset.subset_insert a s
    have H := ih (fun i hi => hf i (sub hi)) (fun i hi => hg i (sub hi))
      (fun i hi => diff i (sub hi))
    have L : |∏ i ∈ s, g i| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg (fun i hi => (hg i (sub hi)).1))]
      exact Finset.prod_le_one₀ (fun i hi => (hg i (sub hi)).1) (fun i hi => (hg i (sub hi)).2)
    have b := hf a (Finset.mem_insert_self _ _)
    have A := mul_le_mul_of_nonneg_right
      (show |f a| ≤ 1 by rw [abs_of_nonneg b.1];exact b.2)
      (abs_nonneg ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
    have B := mul_le_mul_of_nonneg_left L (abs_nonneg (f a - g a))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one, show f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) + (f a - g a) * (∏ i ∈ s, g i) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    linarith [diff a (Finset.mem_insert_self _ _)]

namespace Mesh
variable {α Ω : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {G : Mesh α}

theorem representative_error {A : α → Set Ω} {T : α → Finset α} {s : Finset α}
    {f g : α → ℝ} {e r η b : ℝ} (hb : 0 < b)
    (sub : ∀ i ∈ s, T i ⊆ G.earlier i)
    (extra : ∀ i ∈ s, (∑ j ∈ G.earlier i \ T i, P.real (joint A (insert j s))) ≤ b * r)
    (hf : ∀ i ∈ s, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i ∈ s, g i ∈ Icc (0:ℝ) 1)
    (diff : ∀ i ∈ s, |f i - g i| ≤ e)
    (finite : |P.real (joint (test A T) s) / b - ∏ i ∈ s, f i| ≤ η) :
    |P.real (joint (G.keep A) s) / b - ∏ i ∈ s, g i| ≤ η + s.card * (r + e) := by
  have B : |P.real (joint (G.keep A) s) / b - P.real (joint (test A T) s) / b| ≤
      s.card * r := by
    rw [← sub_div,abs_div,abs_of_pos hb,div_le_iff₀ hb]
    exact (G.truncate_bound sub extra).trans (le_of_eq (by ring))
  refine (abs_sub_le _ (P.real (joint (test A T) s) / b) _).trans ?_
  refine (add_le_add B ((abs_sub_le _ (∏ i ∈ s, f i) _).trans
    (add_le_add finite (product_error s hf hg diff)))).trans ?_
  exact le_of_eq (by ring)

end Mesh
end KiwiLean.S0003
