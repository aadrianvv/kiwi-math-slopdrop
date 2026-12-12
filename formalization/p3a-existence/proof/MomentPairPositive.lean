import MomentBadTuples
import CrossPairMomentLower

namespace KiwiLean.P3a
open scoped BigOperators Classical

theorem pair_partition_product_nonnegative {ι ν : Type*} [Fintype ι]
    (neg : ν≃ν) (f : ν→ℚ) (hf : Function.Injective f) (hn : ∀ i,f (neg i)=-f i)
    (a : ν→ℂ) (ha : ∀ i,a (neg i)=star (a i))
    (x : ι→ν) (B : Finset (Finset ι)) (hB : partitionPairsFor f x B) :
    0≤(∏ i,a (x i)).re := by
  classical
  have H (C : Finset ι) (hC : C∈B) :
      ∃ r : ℝ, 0≤r ∧ (∏ i∈C,a (x i))=(r:ℂ) := by
    obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp (hB.2 C hC)
    have h := (hB.1.2.2 {i,j} hC).2.1
    rw [Finset.sum_pair hij] at h
    have H' : x j=neg (x i) := by
      apply hf
      rw [hn]
      change f (x i)+f (x j)=0 at h
      linarith only [h]
    refine ⟨‖a (x i)‖^2,sq_nonneg _,?_⟩
    rw [Finset.prod_pair hij,H',ha]
    change a (x i) * (starRingEnd ℂ) (a (x i)) = _
    rw [Complex.mul_conj,Complex.sq_norm]
  choose r hr using H
  let R (C : Finset ι) := if h : C∈B then r C h else 0
  have he : (∏ i,a (x i)) = ((∏ C∈B,R C : ℝ):ℂ) := by
    rw [←hB.1.1,Finset.prod_biUnion hB.1.2.1,Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun C hC => ?_
    dsimp only [R]
    rw [dite_eq_left hC]
    exact (hr C hC).2
  rw [he,Complex.ofReal_re]
  exact Finset.prod_nonneg (fun C hC => by
    dsimp only [R]
    rw [dite_eq_left hC]
    exact (hr C hC).1)

#print axioms pair_partition_product_nonnegative
end KiwiLean.P3a
