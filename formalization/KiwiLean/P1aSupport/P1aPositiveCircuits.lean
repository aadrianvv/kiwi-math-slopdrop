module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.P1a
universe u v
open Set
open scoped BigOperators

/-- Finite strict separation fails exactly when the rows contain a
positive normalized dependence. An affinely independent support can be
chosen, so this is a positive circuit in the usual linear sense. -/
theorem strict_rows_iff_zero_not_mem_convexHull {I E : Type*} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I→E) :
    (∃ f : E→L[ℝ] ℝ,∀ i,0<f (a i)) ↔ (0:E)∉convexHull ℝ (range a) := by
  constructor
  · rintro ⟨f,hf⟩ hzero
    have H : ∀ x∈convexHull ℝ (range a), 0<f x := by
      apply convexHull_min
      · rintro _ ⟨i,rfl⟩; exact hf i
      · exact convex_halfSpace_gt f.toLinearMap.isLinear 0
    simpa using H 0 hzero
  · intro hn
    obtain ⟨f,b,hb,hp⟩ := geometric_hahn_banach_point_closed
      (convex_convexHull ℝ _) ((finite_range a).isCompact_convexHull ℝ).isClosed hn
    refine ⟨f,fun i => ?_⟩
    have H := hp (a i) (subset_convexHull ℝ _ ⟨i,rfl⟩)
    simpa using hb.trans H

theorem positive_circuit_of_no_separator {I : Type u} {E : Type v} [Finite I]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : I→E) (h : ¬∃ f : E→L[ℝ] ℝ,∀ i,0<f (a i)) :
    ∃ (J : Type v) (_ : Fintype J) (e : J→I) (w : J→ℝ),
      Function.Injective e ∧ AffineIndependent ℝ (a ∘ e) ∧ (∀ j,0<w j) ∧
        ∑ j,w j=1 ∧ ∑ j,w j • a (e j)=0 := by
  classical
  have H := Classical.not_not.mp (mt (strict_rows_iff_zero_not_mem_convexHull a).mpr h)
  obtain ⟨J,inst,z,w,hz,hi,ho,hs,hh⟩ := eq_pos_convex_span_of_mem_convexHull H
  have Hr (j : J) : z j∈range a := hz ⟨j,rfl⟩
  choose e he using Hr
  have HE : a ∘ e=z := funext he
  refine ⟨J,inst,e, w,?_ ,by rw [HE]; exact hi,ho,hs,?_⟩
  · intro i j h
    apply hi.injective
    rw [←he i,←he j,h]
  · simpa only [he] using hh

/-- Every linear relation on a positive normalized circuit is proportional
to the given relation. In particular removing any one row leaves an
independent family. -/
theorem proportional_relation_on_positive_circuit {J E : Type*} [Fintype J]
    [AddCommGroup E] [Module ℝ E] (a : J→E) (w : J→ℝ)
    (hi : AffineIndependent ℝ a) (hw : ∑ j,w j=1) (hrel : ∑ j,w j • a j=0)
    (q : J→ℝ) (hq : ∑ j,q j • a j=0) :
    ∀ j,q j=(∑ i,q i)*w j := by
  classical
  let c := ∑ i,q i
  let v (j : J) := q j-c*w j
  have hv : ∑ j,v j=0 := by
    simp [v,Finset.sum_sub_distrib,←Finset.mul_sum,hw,c]
  have hV : Finset.univ.weightedVSub a v = (0:E) := by
    rw [Finset.weightedVSub_eq_linear_combination _ hv]
    change (∑ j,(q j-c*w j) • a j)=0
    simp_rw [sub_smul,Finset.sum_sub_distrib,mul_smul,←Finset.smul_sum,hq,hrel,smul_zero,sub_zero]
  have hz := (affineIndependent_iff_of_fintype ℝ a).mp hi v hv hV
  exact fun j => sub_eq_zero.mp (hz j)

#print axioms positive_circuit_of_no_separator
#print axioms proportional_relation_on_positive_circuit
end KiwiLean.P1a
