import KiwiLean.R552.QuadraticToggleMoments
import KiwiLean.R552.QuadraticCovariance

/-! Exact mixed covariance between the weighted selected score and the
centered toggle field after reserving a fixed set of free vertices. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem gibbsMean_selected_toggle {u v a b : V} (he : G.Adj a b) (x : ℝ)
    (A : Finset V) (hA : Disjoint A s(a,b).toFinset) :
    gibbsMean G x (fun M => (selectedFlag s(u,v) M * freeTest A M) *
        testedToggle A x a b M) =
      if s(u,v) = s(a,b) then x * freeProbability G x (insert a (insert b A)) else 0 := by
  by_cases h : s(u,v) = s(a,b)
  · simp only [h,ite_true]
    have H := gibbsMean_congr G x
      (f := fun M => (selectedFlag s(a,b) M * freeTest A M) * testedToggle A x a b M)
      (g := fun M => selectedFlag s(a,b) M * freeTest A M)
      (fun M => by
        unfold testedToggle centeredToggle selectedFlag vacantPairFlag freeTest
        by_cases hs : s(a,b) ∈ M.1
        · have ha : a ∉ free M.1 := fun hh =>
            mem_free.mp hh _ hs (Sym2.mem_iff.mpr (Or.inl rfl))
          by_cases hf : A ⊆ free M.1 <;> simp [-mem_free,hs,ha,hf]
        · simp [hs])
    rw [H,gibbsMean_selected_reserve G he x A hA]
  · simp only [h,ite_false]
    have H := gibbsMean_congr G x
      (f := fun M => (selectedFlag s(u,v) M * freeTest A M) * testedToggle A x a b M)
      (g := fun M => centeredToggle x a b M * (selectedFlag s(u,v) M * freeTest A M))
      (fun M => by unfold testedToggle freeTest; split <;> ring)
    rw [H]
    apply gibbsMean_toggle_centered G he x
    intro M _ _
    rw [selectedFlag_insert_of_ne M.1 h,freeTest_insert_disjoint A M.1 _ hA]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem gibbsMean_weighted_mixed (p q : ι → V) (w : ι → ℝ)
    (hinj : Function.Injective fun i => s(p i,q i))
    (hE : ∀ i, G.Adj (p i) (q i)) (x : ℝ)
    (A : Finset V) (hA : ∀ i, Disjoint A s(p i,q i).toFinset) :
    gibbsMean G x (fun M => (∑ i, w i * (selectedFlag s(p i,q i) M * freeTest A M)) *
        (∑ i, w i * testedToggle A x (p i) (q i) M)) =
      ∑ i, w i^2 * (x * freeProbability G x (insert (p i) (insert (q i) A))) := by
  calc
    _ = gibbsMean G x (fun M => ∑ i, ∑ j, w i*w j *
        ((selectedFlag s(p i,q i) M * freeTest A M) * testedToggle A x (p j) (q j) M)) := by
      apply gibbsMean_congr
      intro M
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by
      simp only [gibbsMean_sum,gibbsMean_const_mul]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single i]
      · rw [gibbsMean_selected_toggle G (hE i) x A (hA i)]
        simp [pow_two]
      · intro j _ hj
        have hne : s(p i,q i) ≠ s(p j,q j) := fun h => hj (hinj h).symm
        rw [gibbsMean_selected_toggle G (hE j) x A (hA j)]
        simp [hne]
      · simp

#print axioms gibbsMean_selected_toggle
#print axioms gibbsMean_weighted_mixed

end KiwiLean.R552
