module

public import KiwiLean.SpeyerP2bcSupport.P2bConvexPrice
public import Mathlib.Analysis.Convex.Topology

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Classical BigOperators

variable {I J : Type*} [Fintype I] [Finite J]

noncomputable def pricedValue (p : I→ℝ) (x : (I→ℝ)×ℝ) : ℝ :=
  x.2+∑ i,p i*x.1 i

theorem pricedValue_convexCombination {K : Type*} [Fintype K] (p : I→ℝ)
    (w : K→ℝ) (v : K→(I→ℝ)×ℝ) :
    pricedValue p (∑ k,w k • v k)=∑ k,w k*pricedValue p (v k) := by
  simp only [pricedValue,Prod.snd_sum,Prod.fst_sum,Finset.sum_apply,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  change p i * (w k * (v k).1 i) = _
  ring

theorem finite_convex_price_selectors (v : J→(I→ℝ)×ℝ)
    (witness : ∃ x∈convexHull ℝ (range v),∀ i,1 < x.1 i) :
    ∃ p : I→ℝ, ∀ i, ∃ j : J, 1 < (v j).1 i ∧ ∀ k,pricedValue p (v k)≤pricedValue p (v j) := by
  let S := convexHull ℝ (range v)
  obtain ⟨x,hx,hxp,hmax⟩ := convex_log_barrier_prices ((Set.finite_range v).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) witness
  let p : I→ℝ := fun i=>(x.1 i-1)⁻¹
  have H (y) (hy : y∈S) : pricedValue p y≤pricedValue p x := by
    have Q := hmax y hy
    have S₀ : (∑ i,(y.1 i-x.1 i)/(x.1 i-1))=(∑ i,p i*y.1 i)-(∑ i,p i*x.1 i) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [p,div_eq_mul_inv]
      ring
    rw [S₀] at Q
    unfold pricedValue
    linarith
  refine ⟨p,?_⟩
  intro i
  obtain ⟨K,inst,w,z,wn,ws,hz,xEq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let : Fintype K := inst
  have HV : ∀ k,pricedValue p (z k)≤pricedValue p x :=
    fun k=>H _ (subset_convexHull ℝ _ (hz k))
  have Hw : ∑ k,w k*(pricedValue p x-pricedValue p (z k))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,ws,one_mul,←pricedValue_convexCombination]
    rw [xEq]
    ring
  have tight (k : K) (wk : 0<w k) : pricedValue p (z k)=pricedValue p x := by
    have H₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (wn j) (sub_nonneg.mpr (HV j)))).mp Hw k (Finset.mem_univ _)
    exact sub_eq_zero.mp ((mul_eq_zero.mp H₀).resolve_left wk.ne') |>.symm
  have some_large : ∃ k, (0<w k) ∧ 1 < (z k).1 i := by
    by_contra! h
    have ub : ∑ k,w k*(z k).1 i≤∑ k,w k := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hw : 0<w k
      · exact (mul_le_mul_of_nonneg_left (h k hw) (wn k)).trans_eq (mul_one _)
      · have w0 : w k=0 := le_antisymm (le_of_not_gt hw) (wn k)
        simp [w0]
    have eq : x.1 i=∑ k,w k*(z k).1 i := by rw [←xEq,Prod.fst_sum,Finset.sum_apply]; rfl
    rw [←eq,ws] at ub
    exact (not_le_of_gt (hxp i)) ub
  obtain ⟨k,hk₁,hk₂⟩ := some_large
  obtain ⟨j,hj⟩ := hz k
  refine ⟨j,hj.symm ▸ hk₂,?_⟩
  intro k'
  rw [hj,tight k hk₁]
  exact H _ (subset_convexHull ℝ _ (mem_range_self k'))

#print axioms finite_convex_price_selectors
end KiwiLean.Speyer.Structure.Penultimate
