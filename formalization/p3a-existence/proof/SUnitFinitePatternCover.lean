import SUnitFinitePatternSum

namespace KiwiLean.P3a
open scoped BigOperators

theorem finite_cover_sum_le_sum_sums {ι ν : Type*}
    (R : Finset ι) (V : ι→Finset ν) (T : Finset ν)
    (hT : ∀ t∈T,∃ i∈R,t∈V i)
    (w : ν→ℝ) (hw : ∀ t,0≤w t) :
    (∑ t∈T,w t) ≤ ∑ i∈R,∑ t∈V i,w t := by
  classical
  induction R using Finset.induction_on generalizing T with
  | empty =>
    have H : T=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hT x hx)
    simp [H]
  | insert i R hi ih =>
    let U := T∩V i
    let W := T\V i
    have H : U∪W=T := by ext t; simp [U,W]; tauto
    have hdis : Disjoint U W := by
      apply Finset.disjoint_left.mpr
      intro t ht ht'
      exact (Finset.mem_sdiff.mp ht').2 (Finset.mem_inter.mp ht).2
    have hWU (t : ν) (ht : t∈W) : ∃ j∈R,t∈V j := by
      obtain ⟨j,hj,hj'⟩ := hT t (Finset.mem_sdiff.mp ht).1
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ((Finset.mem_sdiff.mp ht).2 hj').elim
      · exact ⟨j,hj,hj'⟩
    rw [←H,Finset.sum_union hdis,Finset.sum_insert hi]
    apply add_le_add
    · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun t _ _ => hw t)
    · exact ih W hWU

theorem finite_projective_patterns_total_bound {ν : Type*} [Fintype ν]
    (k : ℕ) (f : ν→ℚ) (hf : Function.Injective f)
    (R : Finset (Fin (k+2)→ℚ)) (hR : ∀ r∈R,∀ j,r j≠0)
    (T : Finset (Fin (k+2)→ν))
    (hT : ∀ v∈T,∃ r∈R,∀ j,f (v j)=r j*f (v 0))
    (a : ν→ℝ) (ha : ∀ i,0≤a i) (δ : ℝ) (hδ : 0≤δ) (hA : ∀ i,a i≤δ) :
    (∑ v∈T,∏ i,a (v i)) ≤ R.card * (δ^k * ∑ n,(a n)^2) := by
  classical
  calc
    _ ≤ ∑ r∈R,∑ v∈projectivePatternTuples k f r,∏ i,a (v i) :=
      finite_cover_sum_le_sum_sums R (projectivePatternTuples k f) T
        (fun v hv => by
          obtain ⟨r,hr,hv'⟩ := hT v hv
          exact ⟨r,hr,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv'⟩⟩)
        _ (fun v => Finset.prod_nonneg (fun i _ => ha (v i)))
    _ ≤ ∑ _r∈R,δ^k * ∑ n,(a n)^2 :=
      Finset.sum_le_sum (fun r hr => fixed_projective_tuple_sum_bound k f hf r (hR r hr) a ha δ hδ hA)
    _ = _ := by simp

#print axioms finite_projective_patterns_total_bound
end KiwiLean.P3a
