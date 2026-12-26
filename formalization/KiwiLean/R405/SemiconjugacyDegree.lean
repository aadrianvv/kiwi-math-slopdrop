import KiwiLean.R405.GenuineExceptionalPoints

/-! # The common dynamical degree is not an extra assumption
Counting the same original branched fiber twice using the one-step
semiconjugacy proves deg(f)=deg(g). -/
namespace KiwiLean.R405
open Set Function
noncomputable section
variable {X:Type*} {f g h:X→X}

def twoStageFiber (F:SphereBranchData f) (G:SphereBranchData g) (y:X):Finset X := by
  classical exact (F.fiber y).biUnion G.fiber

theorem mem_twoStageFiber (F:SphereBranchData f) (G:SphereBranchData g) (z y:X) :
    z∈twoStageFiber F G y ↔ f (g z)=y := by
  classical
  change z∈(F.fiber y).biUnion G.fiber ↔ _
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s,hs,h⟩
    exact (congrArg f ((G.mem_fiber _ _).mp h)).trans ((F.mem_fiber _ _).mp hs)
  · intro eq
    exact ⟨g z,(F.mem_fiber _ _).mpr eq,(G.mem_fiber _ _).mpr rfl⟩

theorem twoStageFiber_order_sum (F:SphereBranchData f) (G:SphereBranchData g) (y:X) :
    (∑z∈twoStageFiber F G y,G.e z*F.e (g z))=G.degree*F.degree := by
  classical
  have disj:(F.fiber y :Set X).PairwiseDisjoint G.fiber:=by
    intro a _ b _ neq
    apply Finset.disjoint_left.mpr
    intro x hA hB
    exact neq (((G.mem_fiber x a).mp hA).symm.trans ((G.mem_fiber x b).mp hB))
  change (∑z∈(F.fiber y).biUnion G.fiber,G.e z*F.e (g z))=_
  rw [Finset.sum_biUnion disj]
  calc
    _=∑s∈F.fiber y,(∑z∈G.fiber s,G.e z)*F.e s:=by
      refine Finset.sum_congr rfl fun s _=>?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun z hz=>by rw [(G.mem_fiber _ _).mp hz])
    _=G.degree*F.degree:=by simp_rw [G.fiber_degree];rw [←Finset.mul_sum,F.fiber_degree]

theorem actual_semiconjugacy_degree_eq [Nonempty X] (F:SphereBranchData f)
    (G:SphereBranchData g) (H:SphereBranchData h) (s:Semiconj h g f)
    (prod:∀x,G.e x*H.e (g x)=H.e x*F.e (h x)) : F.degree=G.degree := by
  classical
  let y:X:=Classical.arbitrary X
  have setEq:twoStageFiber H G y=twoStageFiber F H y:=by
    ext z;rw [mem_twoStageFiber,mem_twoStageFiber,s z]
  have e:G.degree*H.degree=H.degree*F.degree:=by
    rw [←twoStageFiber_order_sum H G y,←twoStageFiber_order_sum F H y,setEq]
    exact Finset.sum_congr rfl fun z _=>prod z
  have pos:=H.degree_ge
  have E:F.degree*H.degree=G.degree*H.degree:=(Nat.mul_comm _ _).trans e.symm
  exact Nat.eq_of_mul_eq_mul_right (by omega) E

#print axioms twoStageFiber_order_sum
#print axioms actual_semiconjugacy_degree_eq
end
end KiwiLean.R405
