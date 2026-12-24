import MomentGoodUpper
import CrossPairInjectionMass

namespace KiwiLean.P3a
open scoped BigOperators Classical

noncomputable def zeroSumWords {ι ν : Type*} [Fintype ι] [Fintype ν]
    (f : ν→ℚ) : Finset (ι→ν) :=
  Finset.univ.filter (fun x => ∑ i,f (x i)=0)

theorem zeroSumWords_abs_upper {ι ν : Type*} [Fintype ι] [Fintype ν]
    (q : ℕ) (hq : Fintype.card ι=2*q)
    (neg : ν≃ν) (f : ν→ℚ) (hf : Function.Injective f) (hn : ∀ i,f (neg i)=-f i)
    (a : ν→ℂ) (ha : ∀ i,a (neg i)=star (a i))
    (M B : ℝ) (hM0 : 0≤M) (hM : ∑ i,‖a i‖^2≤M)
    (hB : (∑ x∈signedBadWords (ι:=ι) f,∏ i,‖a (x i)‖)≤B) :
    (∑ x∈zeroSumWords (ι:=ι) f,(∏ i,a (x i)).re) ≤
      ((Fintype.card (Finset (Finset ι)) : ℕ):ℝ)*M^q+B := by
  classical
  let V (t : Bool) : Finset (ι→ν) := if t then signedGoodWords f else signedBadWords f
  have HC (x : ι→ν) (hx : x∈zeroSumWords f) : ∃ t∈(Finset.univ:Finset Bool),x∈V t := by
    by_cases h : ∃ p,partitionPairsFor f x p
    · exact ⟨true,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    · exact ⟨false,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hx).2,h⟩⟩
  have HH := finite_cover_sum_le_sum_sums Finset.univ V (zeroSumWords f) HC (fun x => ∏ i,‖a (x i)‖)
    (fun x => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have HG := finite_good_word_mass_bound (ι:=ι) q hq neg f hf hn (fun i => ‖a i‖)
    (fun _ => norm_nonneg _) (fun i => by rw [ha,norm_star]) M hM hM0
  calc
    _ ≤ ∑ x∈zeroSumWords (ι:=ι) f,∏ i,‖a (x i)‖ := by
      apply Finset.sum_le_sum
      intro x _
      rw [←norm_prod]
      exact Complex.re_le_norm _
    _ ≤ ∑ t : Bool,∑ x∈V t,∏ i,‖a (x i)‖ := HH
    _ ≤ _ := by
      rw [Fintype.sum_bool]
      change (∑ x∈signedGoodWords (ι:=ι) f,∏ i,‖a (x i)‖)+
        (∑ x∈signedBadWords (ι:=ι) f,∏ i,‖a (x i)‖)≤_
      exact add_le_add HG hB

set_option maxHeartbeats 800000 in
theorem zeroSumWords_cross_lower {ν : Type*} [Fintype ν]
    (q : ℕ) (neg : ν≃ν) (f : ν→ℚ) (hf : Function.Injective f) (hn : ∀ i,f (neg i)=-f i)
    (a : ν→ℂ) (ha : ∀ i,a (neg i)=star (a i)) (B : ℝ)
    (hB : (∑ x∈signedBadWords (ι:=Fin q⊕Fin q) f,∏ i,‖a (x i)‖)≤B) :
    (Nat.factorial q:ℝ)*(∑ x∈Finset.univ.filter (fun x : Fin q→ν => Function.Injective x),
      ∏ j,‖a (x j)‖^2)-B ≤
      ∑ x∈zeroSumWords (ι:=Fin q⊕Fin q) f,(∏ i,a (x i)).re := by
  let T := zeroSumWords (ι:=Fin q⊕Fin q) f
  let G := T.filter (fun x => 0≤(∏ i,a (x i)).re)
  let N := T.filter (fun x => ¬0≤(∏ i,a (x i)).re)
  have hsubset : distinctLeftCrossPairs q neg ⊆ G := by
    intro x hx
    obtain ⟨⟨p,y⟩,hp,rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simp,?_⟩,?_⟩
    · rw [Fintype.sum_sum_type]
      simp only [crossPairWord,Sum.elim_inl,Sum.elim_inr,hn,Finset.sum_neg_distrib]
      have H := Fintype.sum_equiv p.symm (fun j => f (y (p.symm j))) (fun j => f (y j)) (fun _ => rfl)
      rw [H,add_neg_cancel]
    · rw [crossPairWord_product q neg a ha,Complex.ofReal_re]
      exact Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have Hgood : (∑ x∈distinctLeftCrossPairs q neg,(∏ i,a (x i)).re) ≤
      ∑ x∈G,(∏ i,a (x i)).re :=
    Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun x hx _ => (Finset.mem_filter.mp hx).2)
  have Hbad : (∑ x∈N,∏ i,‖a (x i)‖)≤B := by
    apply Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      |>.trans hB
    intro x hx
    obtain ⟨ht,hn'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨by simp,(Finset.mem_filter.mp ht).2,?_⟩
    rintro ⟨B,hB⟩
    exact hn' (pair_partition_product_nonnegative neg f hf hn a ha x B hB)
  have Hn : -(∑ x∈N,(∏ i,a (x i)).re)≤B := by
    rw [←Finset.sum_neg_distrib]
    apply (Finset.sum_le_sum (s:=N) (f:=fun x => -(∏ i,a (x i)).re) (g:=fun x => ∏ i,‖a (x i)‖) ?_).trans Hbad
    intro x _
    rw [←norm_prod]
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [distinctLeftCrossPairs_total q neg a ha] at Hgood
  change _ ≤ ∑ x∈T,(∏ i,a (x i)).re
  rw [←Finset.sum_filter_add_sum_filter_not T (fun x => 0≤(∏ i,a (x i)).re)]
  change _ ≤ (∑ x∈G,(∏ i,a (x i)).re)+(∑ x∈N,(∏ i,a (x i)).re)
  linarith only [Hgood,Hn]

#print axioms zeroSumWords_cross_lower
#print axioms zeroSumWords_abs_upper
end KiwiLean.P3a
