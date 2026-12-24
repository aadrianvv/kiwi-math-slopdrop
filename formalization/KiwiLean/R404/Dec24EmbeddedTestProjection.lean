import KiwiLean.R404.Dec23GPSQuadPredecessors
import KiwiLean.R404.Dec24HereditaryRestriction
/-! Global chart tests really are parametrized topological squares, with
the source's two distinguished sides.  The family maps continuously into
all continuous injective square maps (compact-open = uniform topology
for our Euclidean plane).  This requires no assertion that arbitrary
embedded squares possess global chart extensions. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set TopologicalSpace Filter
open scoped Topology
variable {X : Type*} [TopologicalSpace X]
abbrev StdSquare := Horiz × Horiz
abbrev EmbeddedTest (X : Type*) [TopologicalSpace X] := {f : C(StdSquare,X) // Function.Injective f}
def heightCoordinate (v : Horiz) : Vert := ⟨2*(v:ℝ)-1,by linarith only [v.2.1],by linarith only [v.2.2]⟩
theorem heightCoordinate_onto : Function.Surjective heightCoordinate := by
  intro t
  refine ⟨⟨((t:ℝ)+1)/2,by linarith only [t.2.1],by linarith only [t.2.2]⟩,Subtype.ext ?_⟩
  change 2*(((t:ℝ)+1)/2)-1=t
  ring

def embeddedMap (q : Quad X) : C(StdSquare,X) where
  toFun z := pt q z.1 (heightCoordinate z.2)
  continuous_toFun := by
    have H : Continuous (fun z : StdSquare => (q, (z.1:ℝ), 2*(z.2:ℝ)-1)) := by fun_prop
    exact continuous_pt.comp H

theorem embeddedMap_injective (q : Quad X) : Function.Injective (embeddedMap q) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have H := q.chart.symm.injective (show q.chart.symm _ = q.chart.symm _ from h)
  have xeq := congrArg Prod.fst H
  have yeq := congrArg Prod.snd H
  change (1-(x:ℝ))*q.left+(x:ℝ)*q.right=(1-(u:ℝ))*q.left+(u:ℝ)*q.right at xeq
  change (2*(y:ℝ)-1)*q.halfWidth=(2*(v:ℝ)-1)*q.halfWidth at yeq
  have xzero : ((x:ℝ)-(u:ℝ))*(q.right-q.left)=0 := by linarith only [xeq]
  have xraw := (mul_eq_zero.mp xzero).resolve_right (sub_ne_zero.mpr q.left_lt_right.ne')
  have yraw := (mul_right_cancel₀ q.width_pos.ne' yeq)
  exact Prod.ext (Subtype.ext (sub_eq_zero.mp xraw)) (Subtype.ext (by linarith only [yraw]))

def embeddedTest (q : Quad X) : EmbeddedTest X := ⟨embeddedMap q,embeddedMap_injective q⟩
theorem continuous_embeddedTest : Continuous (embeddedTest (X:=X)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  have H : Continuous (fun u : Quad X × StdSquare => (u.1,(u.2.1:ℝ),2*(u.2.2:ℝ)-1)) := by fun_prop
  exact continuous_pt.comp H

theorem embeddedTest_range (q : Quad X) : range (embeddedTest q).val = rectangle q := by
  rw [←coe_rectK]
  ext w
  change (∃ z : StdSquare,pt q z.1 (heightCoordinate z.2)=w) ↔
    ∃ z : Horiz × Vert,z∈(⊤:Compacts (Horiz × Vert)) ∧ pt q z.1 z.2=w
  constructor
  · rintro ⟨⟨s,t⟩,rfl⟩; exact ⟨(s,heightCoordinate t),mem_univ _,rfl⟩
  · rintro ⟨⟨s,t⟩,_,ht⟩
    obtain ⟨v,rfl⟩ := heightCoordinate_onto t
    exact ⟨(s,v),ht⟩

def horizontalEnd (b : Bool) : Horiz := if b then ⟨1,by norm_num,le_rfl⟩ else ⟨0,le_rfl,by norm_num⟩
theorem horizontalEnd_val (b : Bool) : ((horizontalEnd b : Horiz):ℝ) = if b then 1 else 0 := by
  cases b <;> rfl
theorem embeddedTest_side (q : Quad X) (b : Bool) :
    range (fun t : Horiz => (embeddedTest q).val (horizontalEnd b,t)) = side q b := by
  rw [←coe_sideK]
  ext w
  change (∃ t : Horiz,pt q ((horizontalEnd b:Horiz):ℝ) (heightCoordinate t)=w) ↔
    ∃ z : Vert,z∈(⊤:Compacts Vert) ∧ pt q (if b then 1 else 0) z=w
  rw [horizontalEnd_val]
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨heightCoordinate t,mem_univ _,rfl⟩
  · rintro ⟨t,_,ht⟩
    obtain ⟨v,rfl⟩ := heightCoordinate_onto t
    exact ⟨v,ht⟩

#print axioms continuous_embeddedTest
#print axioms embeddedTest_range
#print axioms embeddedTest_side
end KiwiLean.R404.GPSQuad
