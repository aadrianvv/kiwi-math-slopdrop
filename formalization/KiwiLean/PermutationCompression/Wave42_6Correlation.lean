import KiwiLean.PermutationCompression.Wave42_6ImageMoments
import KiwiLean.PermutationCompression.Wave42_6Lower

namespace KiwiLean.Wave42_6
open scoped BigOperators
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem real_sum_product_split (f : α → α → ℝ) :
    (∑ i : α, ∑ j : α, f i j) =
      (∑ i : α,f i i) + ∑ ij ∈ (Finset.univ : Finset α).offDiag, f ij.1 ij.2 := by
  rw [← Finset.sum_product',← Finset.diag_union_offDiag,Finset.sum_union (Finset.disjoint_diag_offDiag _),
    Finset.sum_diag]

theorem offDiag_product_sum (f : α → ℝ) (h : ∑ i : α, f i = 0) :
    (∑ ij ∈ (Finset.univ : Finset α).offDiag, f ij.1*f ij.2) = -∑ i : α,(f i)^2 := by
  have E := real_sum_product_split (f:=fun i j => f i * f j)
  simp_rw [← Finset.mul_sum] at E
  rw [← Finset.sum_mul,h,mul_zero] at E
  simpa only [pow_two] using (eq_neg_of_add_eq_zero_right E.symm)

theorem permMean_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm α → ℝ) :
    permMean (fun p => ∑ i∈s,f i p) = ∑ i∈s,permMean (f i) := by
  unfold permMean
  rw [Finset.sum_comm,Finset.sum_div]

theorem permMean_add (f g : Equiv.Perm α → ℝ) :
    permMean (fun p => f p + g p) = permMean f + permMean g := by
  unfold permMean
  rw [Finset.sum_add_distrib,add_div]

theorem permMean_correlation_sq (x y : α → ℝ)
    (hx : ∑ i : α,x i = 0) (hy : ∑ i : α,y i = 0)
    (hX : ∑ i : α,(x i)^2 = 1) (hY : ∑ i : α,(y i)^2 = 1)
    (hd : 2 ≤ Fintype.card α) :
    permMean (fun p => (∑ i : α,x (p i)*y i)^2) = 1/((Fintype.card α : ℝ)-1) := by
  have hD : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hd
  have h0 : (Fintype.card α : ℝ) ≠ 0 := by linarith
  have h1 : (Fintype.card α : ℝ)-1 ≠ 0 := by linarith
  have K (p : Equiv.Perm α) :
      (∑ i : α,x (p i)*y i)^2 =
        (∑ i : α,(y i)^2*(x (p i))^2) +
        ∑ ij ∈ (Finset.univ : Finset α).offDiag,
          (y ij.1*y ij.2)*(x (p ij.1)*x (p ij.2)) := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [real_sum_product_split]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  simp_rw [K]
  rw [permMean_add,permMean_finset_sum,permMean_finset_sum]
  simp_rw [permMean_const_mul,permMean_one_image (fun a => (x a)^2),hX]
  have F : (∑ ij ∈ (Finset.univ : Finset α).offDiag,
      (y ij.1*y ij.2)*permMean (fun p => x (p ij.1)*x (p ij.2))) =
      ∑ ij ∈ (Finset.univ : Finset α).offDiag,
        (y ij.1*y ij.2)*(-1/((Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1))) := by
    apply Finset.sum_congr rfl
    intro ij hij
    have H := (Finset.mem_offDiag.mp hij).2.2
    rw [permMean_two_images (fun a b => x a*x b) H,offDiag_product_sum x hx,hX]
  rw [F,← Finset.sum_mul,hY,← Finset.sum_mul,offDiag_product_sum y hy,hY]
  field_simp
  ring

#print axioms permMean_correlation_sq
end KiwiLean.Wave42_6
