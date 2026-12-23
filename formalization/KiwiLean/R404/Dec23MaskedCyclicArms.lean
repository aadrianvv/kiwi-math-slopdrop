import KiwiLean.R404.Dec23CoreMaskedArms
import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal GPSLocal
open scoped Classical
theorem real_alternating_arms_after_one_defect {w:Config}{c:Site}{t s:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t)
    (s2:2≤s)(room:boxAround x.val (s+1)⊆boxAround c t)
    (away:Disjoint (boxAround x.val (s+1)) (boxAround c 1∪{y|latticeDist c y=t})):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧ physicalArms x.val s (kill Z w):=by
  obtain ⟨Z,zl,out,actual,pos,neg⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,zl,out,actual,physical_pivot s2 room away pos neg⟩

#print axioms real_alternating_arms_after_one_defect

end KiwiLean.R404.Triangular.ArmMenger
