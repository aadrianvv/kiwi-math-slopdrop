import KiwiLean.R404.Dec25CorridorMeasurableCross
import KiwiLean.R398.HalfRingBoxArm
import KiwiLean.R404.TriangularAttachmentFreshBox

/-! A vanishing-width rectangular room carrying a crossing between
macroscopically separated banks costs only one ordinary arm at a single
deterministic cross-section. No estimate proportional to the length of
the strip and no near-critical input is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology

def readAxis (s:Bool)(z:Site):ℤ:=if s then z.2 else z.1

theorem reach_section {D:Set Site}{x y:Site}(w:Walk D x y)(s:Bool){k:ℤ}
    (l:readAxis s x≤k)(r:k≤readAxis s y):
    ∃z∈D,readAxis s z=k ∧ Walk D x z:=by
  let V:=D∩{v|Walk D x v}
  have walk:Walk V x y:=w.restrict_of_component (fun _ z=>z)
  cases s
  · obtain ⟨z,⟨d,path⟩,atK⟩:=walk.visits_coordinate l r
    exact ⟨z,d,atK,path⟩
  let f:=orientSite true false
  have p:Walk (f ⁻¹' V) (f x) (f y):=walk.orient_of_mapsTo true false (fun q h=>by
    change orientSite true false (orientSite true false q)∈V
    rwa [orientSite_involutive true false q])
  obtain ⟨z,d,atK⟩:=p.visits_coordinate l r
  exact ⟨f z,d.1,atK,d.2⟩

theorem section_arm_inclusion (D P Q:Set Site)(s:Bool)(c:Site)(a b:ℕ)
    (left:∀x∈P,readAxis s x≤readAxis s c)(right:∀y∈Q,readAxis s c≤readAxis s y)
    (gate:∀z∈D,readAxis s z=readAxis s c→z∈boxAround c a)
    (far:∀x∈P,x∉boxAround c b):
    (⋃e:Bool,colourCross D P Q e)⊆BoxArm c a b ∪ BoxArmBlack c a b:=by
  rintro u hit
  obtain ⟨e,x,old,y,new,w⟩:=mem_iUnion.mp hit
  obtain ⟨z,d,hk,path⟩:=reach_section w s (left x old) (right y new)
  cases e
  · exact .inr ⟨z,gate z d.1 hk,x,far x old,path.symm.mono (fun _ hz=>by
      change (!u _)=true;rw [show u _=false from hz.2];rfl)⟩
  exact .inl ⟨z,gate z d.1 hk,x,far x old,path.symm.mono (fun _ hz=>hz.2)⟩

theorem thin_section_budget {ε:ℝ}(ep:0<ε):
    ∃M:ℕ,1≤M ∧ ∀(D P Q:Set Site)(s:Bool)(c:Site)(a b:ℕ),20≤a → M*a≤b →
      (∀x∈P,readAxis s x≤readAxis s c)→(∀y∈Q,readAxis s c≤readAxis s y)→
      (∀z∈D,readAxis s z=readAxis s c→z∈boxAround c a)→(∀x∈P,x∉boxAround c b)→
      (siteLaw critical).real (⋃e:Bool,colourCross D P Q e)≤ε:=by
  obtain ⟨k,kp,o⟩:=critical_boxArm_small (ε/2) (by linarith)
  obtain ⟨l,_,d⟩:=critical_boxArmBlack_small (ε/2) (by linarith)
  refine ⟨max k l,kp.trans (le_max_left ..),fun D P Q s c a b ap sep lp rq gt far=>?_⟩
  apply (measureReal_mono (section_arm_inclusion D P Q s c a b lp rq gt far)).trans
  apply (measureReal_union_le ..).trans
  have h:=o c a b ap ((Nat.mul_le_mul_right a (le_max_left k l)).trans sep)
  have f:=d c a b ap ((Nat.mul_le_mul_right a (le_max_right k l)).trans sep)
  linarith

#print axioms reach_section
#print axioms thin_section_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
