import KiwiLean.PermutationCompression.Wave42_6Blocks

namespace KiwiLean.Wave42_6
open scoped BigOperators RealInnerProductSpace
variable {α : Type*} [Fintype α] [DecidableEq α]

local notation "E" => EuclideanSpace ℝ α

theorem permMean_nonneg (f : Equiv.Perm α → ℝ) (hf : ∀ p, 0≤f p) :
    0≤permMean f :=
  div_nonneg (Finset.sum_nonneg fun p _ => hf p) (by positivity)

theorem permMean_mono {f g : Equiv.Perm α → ℝ} (h : ∀ p, f p≤g p) :
    permMean f≤permMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (by positivity)

theorem permMean_const_mul (a : ℝ) (f : Equiv.Perm α → ℝ) :
    permMean (fun p => a * f p) = a*permMean f := by
  unfold permMean
  rw [← Finset.mul_sum,mul_div_assoc]

theorem compressionMean_of_sparse_witness
    {V : Submodule ℝ E} {s : Finset α} {m : ℝ}
    (hm : 0 < m)
    (hW : ∀ i∈s, ∃ w ∈ V, ‖w‖=1 ∧ |w i|=1/Real.sqrt m ∧ ∀ j∉s, w j=0) :
    (1/m)*oneOverlapProb s ≤ permMean (compressionSize V) := by
  rw [oneOverlapProb,← permMean_const_mul]
  apply permMean_mono
  intro p
  by_cases hp : (overlap s p).card = 1
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hp
    simpa [hp] using sparse_compression_one_overlap ha hm hW
  · simpa [hp] using compressionSize_nonneg V p

theorem compressionMean_sparse
    {V : Submodule ℝ E} {s : Finset α} {m : ℝ}
    (hm : 0 < m) (hd : 2 ≤ Fintype.card α)
    (hlo : (Fintype.card α : ℝ)/16 ≤ (s.card : ℝ)^2)
    (hhi : (s.card : ℝ)^2 ≤ (Fintype.card α : ℝ)/4)
    (hW : ∀ i∈s, ∃ w ∈ V, ‖w‖=1 ∧ |w i|=1/Real.sqrt m ∧ ∀ j∉s, w j=0) :
    1/(32*m) ≤ permMean (fun p => ‖compression V p‖) := by
  simp_rw [← compressionSize_eq_norm]
  calc
    _ = (1/m)*(1/32) := by rw [← mul_div_mul_comm,one_mul,mul_comm m]
    _ ≤ (1/m)*oneOverlapProb s :=
      mul_le_mul_of_nonneg_left (oneOverlapProb_sparse s hd hlo hhi) (by positivity)
    _ ≤ _ := compressionMean_of_sparse_witness hm hW

#print axioms compressionMean_sparse
end KiwiLean.Wave42_6
