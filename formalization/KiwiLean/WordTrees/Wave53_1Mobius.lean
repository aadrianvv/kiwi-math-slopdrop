import KiwiLean.WordTrees.Wave53_1Cycles

namespace KiwiLean.Wave53_1
open scoped BigOperators
open Function
variable {X : Type*} [DecidableEq X] [Fintype X]

theorem selected_cycles_unique (F : X → X) {C D : Finset (Finset X)}
    (hC : C⊆cycles F) (hD : D⊆cycles F) (he : C.biUnion id=D.biUnion id) : C=D := by
  have incl {C D : Finset (Finset X)} (hC : C⊆cycles F) (hD : D⊆cycles F)
      (he : C.biUnion id=D.biUnion id) : C⊆D := by
    intro U hU
    obtain ⟨x,hx⟩ := (mem_cycles.mp (hC hU)).1
    have h : x∈C.biUnion id := Finset.mem_biUnion.mpr ⟨U,hU,hx⟩
    rw [he] at h
    obtain ⟨V,hV,hxV⟩ := Finset.mem_biUnion.mp h
    have hEq := cycle_eq_of_overlap (mem_cycles.mp (hC hU)) (mem_cycles.mp (hD hV)) hx hxV
    exact hEq ▸ hV
  exact Finset.Subset.antisymm (incl hC hD he) (incl hD hC he.symm)

omit [DecidableEq X] in
theorem root_only_iff (F : X → X) {x : X} (hx : F x=x) :
    periodicPts F={x} ↔ cycles F={{x}} := by
  classical
  have hxC : IsOrbitCycle F {x} := by
    refine ⟨Finset.singleton_nonempty _,?_,?_⟩
    · intro y hy
      have : y=x := Finset.mem_singleton.mp hy
      simp [this,hx]
    · intro a ha b hb
      have ha' : a=x := Finset.mem_singleton.mp ha
      have hb' : b=x := Finset.mem_singleton.mp hb
      exact ⟨0,ha'.trans hb'.symm⟩
  have hxm := mem_cycles.mpr hxC
  constructor
  · intro h
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hxm)
    intro U hU
    have hU' := mem_cycles.mp hU
    obtain ⟨y,hy⟩ := hU'.1
    have hy' := cycle_points_periodic hU' hy
    rw [h] at hy'
    have hEq := cycle_eq_of_overlap hU' hxC hy ((Finset.mem_singleton).mpr hy')
    exact Finset.mem_singleton.mpr hEq
  · intro h
    ext y
    constructor
    · intro hy
      obtain ⟨U,hU,hyU⟩ := periodic_iff_exists_cycle.mp hy
      have hUm := mem_cycles.mpr hU
      rw [h,Finset.mem_singleton] at hUm
      rw [hUm] at hyU
      exact Finset.mem_singleton.mp hyU
    · intro hy
      change y=x at hy
      exact cycle_points_periodic hxC (Finset.mem_singleton.mpr hy)

/-- The cycle-family expansion after the distinguished root's fixed point
has been imposed. Unlike nontrivial permutation factors, loops are present. -/
theorem root_mobius (F : X → X) {x : X} (hx : F x=x) :
    (if periodicPts F={x} then (1:ℤ) else 0) =
      ∑ C∈((cycles F).erase {x}).powerset,(-1:ℤ)^C.card := by
  classical
  have hS : {x} ∈ cycles F := by
    apply mem_cycles.mpr
    refine ⟨Finset.singleton_nonempty _,?_,?_⟩
    · intro y hy
      have : y=x := Finset.mem_singleton.mp hy
      simp [this,hx]
    · intro a ha b hb
      exact ⟨0,(Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm⟩
  let s := (cycles F).erase {x}
  have h := Finset.prod_sub (fun _ : Finset X => (1:ℤ)) (fun _ => 1) s
  simp only [Finset.prod_const_one,mul_one,sub_self] at h
  rw [←h]
  have eq : s=∅ ↔ cycles F={{x}} := by
    constructor
    · intro h
      have ee := Finset.insert_erase hS
      rw [show (cycles F).erase {x} = ∅ from h] at ee
      exact ee.symm
    · intro h
      simp [s,h]
  by_cases he : s=∅
  · rw [ite_eq_left ((root_only_iff F hx).mpr (eq.mp he)),he,Finset.prod_empty]
  · rw [ite_eq_right (fun h => he (eq.mpr ((root_only_iff F hx).mp h)))]
    exact (Finset.prod_eq_zero
      (Finset.nonempty_iff_ne_empty.mpr he).choose_spec rfl).symm

omit [DecidableEq X] in
theorem joint_family_expansion {R : Type*} [CommSemiring R] (F : X → X) (z : ℕ → R) :
    (∏ U∈cycles F,(1+z U.card)) =
      ∑ C∈(cycles F).powerset,∏ U∈C,z U.card :=
  Finset.prod_one_add _

#print axioms root_mobius
#print axioms joint_family_expansion
end KiwiLean.Wave53_1
