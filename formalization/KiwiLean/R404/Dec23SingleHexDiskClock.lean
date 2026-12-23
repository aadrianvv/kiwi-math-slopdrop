import KiwiLean.R404.Dec23PhysicalPolychromatic
import KiwiLean.R398.CrosscutWalkScan
import KiwiLean.R404.TriangularClockDisk
/-! Identifying DGLZ's one-central-hexagon, alternating, outer-*interior*
edge-contact paths with Kiwi's physical clock. The contact mask need not
contain the unbounded exterior. We sandwich at the level of events and
discard only a bounded microscopic change of the radius. -/
noncomputable section
open Real Set Function Relation MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.PhysicalArm
open KiwiLean.R398.Arm

structure SingleHex (O:Set Site) (ω:Config) where
  direction:Fin 4→Fin 6
  ordered:StrictMono direction
  first:Bool
  endSite:Fin 4→Site
  contact:∀i,∃o∉O, adjacent (endSite i) o
  path:∀i,latticeWalkGraph.Walk (Clock.neighbor (direction i)) (endSite i)
  simple:∀i,(path i).IsPath
  disjoint:Pairwise (Disjoint on fun i=>{q:Site|q∈(path i).support})
  colored:∀i,∀q∈(path i).support,q∈O ∧ q≠0 ∧ ω q=Clock.parityColor first i

def alternatingFaces (O:Set Site) : Set Config := {ω|Nonempty (SingleHex O ω)}

private theorem loop_erase {V:Set Site} {x y:Site} (w:Walk V x y) :
    ∃p:latticeWalkGraph.Walk x y,p.IsPath ∧ ∀q∈p.support,q∈V := by
  obtain ⟨p,hp⟩ := LatticeWalkGraph.walk_with_support w
  exact ⟨p.bypass,p.bypass_isPath,fun z hz=>hp z (p.support_bypass_subset_support hz)⟩

private theorem walk_on_path {u v:Site} (p:latticeWalkGraph.Walk u v) :
    Walk {x:Site|x∈p.support} u v := by
  induction p with
  | nil => exact Walk.refl (by simp)
  | @cons a b c edge q ih =>
    have p₁:Walk {x:Site|x∈(SimpleGraph.Walk.cons edge q).support} a b :=
      (Walk.refl (by simp)).tail edge (by simp [q.start_mem_support])
    exact p₁.trans (ih.mono (by intro x h; exact List.mem_cons_of_mem _ h))

theorem far_to_single_hex {D:ℝ→Set Site} {B r:ℝ} (masks:DiskMasks D B)
    (r1:1≤r) (room:B+1≤r) :
    Clock.alternating (Clock.diskExit (r+B+1)) ⊆ alternatingFaces (D r) := by
  rintro ω ⟨A⟩
  have cut(i:Fin 4):∃t:Site,(∃o∉D r,adjacent t o) ∧ Walk (A.region i ∩ D r) (Clock.neighbor (A.direction i)) t := by
    obtain ⟨b,hb,path⟩:=A.reaches i
    have start:Clock.neighbor (A.direction i)∈D r:=masks.inner _ r1 _
      ((Clock.neighbor_near _).trans (by linarith only [room]))
    have finish:b∉D r := by
      intro q
      have := masks.outer _ r1 _ q
      change r+B+1≤euclideanRadius b at hb
      linarith
    rcases path.stay_or_first_exit start with inside|⟨t,o,w,edge,_,out⟩
    · exact (finish inside.target_mem.2).elim
    · exact ⟨t,⟨o,out,edge⟩,w⟩
  choose t outer walk using cut
  choose p simple support using fun i=>loop_erase (walk i)
  refine ⟨⟨A.direction,A.ordered,A.first,t,outer,p,simple,?_,?_⟩⟩
  · intro i k ne
    exact Set.disjoint_left.mpr fun q hi hk => Set.disjoint_left.mp (A.disjoint ne)
      (support i q hi).1 (support k q hk).1
  · intro i q h
    exact ⟨(support i q h).2,A.colored i q (support i q h).1⟩

theorem single_hex_to_near {D:ℝ→Set Site} {B r:ℝ} (masks:DiskMasks D B) (r1:1≤r) :
    alternatingFaces (D r) ⊆ Clock.alternating (Clock.diskExit (r-B-1)) := by
  rintro ω ⟨A⟩
  refine ⟨⟨A.direction,A.ordered,A.first,(fun i=>{q:Site|q∈(A.path i).support}),
    A.disjoint,(fun i q h=>(A.colored i q h).2),?_⟩⟩
  intro i
  obtain ⟨o,out,edge⟩:=A.contact i
  have lower:r-B<euclideanRadius o := lt_of_not_ge (fun low=>out (masks.inner _ r1 _ low))
  refine ⟨A.endSite i,?_,walk_on_path _⟩
  change r-B-1≤euclideanRadius (A.endSite i)
  linarith only [lower,adjacent_euclideanRadius_le edge]

theorem center_clock_of_single_hex {D:ℝ→Set Site} {B d:ℝ} (masks:DiskMasks D B)
    (law:Clock.Sharp (fun r=>(siteLaw critical).real (alternatingFaces (D r))) d) :
    Clock.Sharp (fun r=>Clock.weight (Clock.diskExit r)) d := by
  let c:=B+1
  have low:=law.shift c
  have high:=law.shift (-c)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [eventually_ge_atTop (2*B+5)] with r h
    have r1:1≤r+c:=by dsimp only [c];linarith only [h,masks.error_nonneg]
    have sub:=single_hex_to_near masks r1
    rw [show r+c-B-1=r by dsimp [c];ring] at sub
    exact mul_le_mul_of_nonneg_right (measureReal_mono (μ:=siteLaw critical) sub (measure_ne_top _ _))
      (Real.rpow_nonneg (by linarith only [h,masks.error_nonneg]) _)
  · filter_upwards [eventually_ge_atTop (2*B+5)] with r h
    have r1:1≤r+(-c):=by dsimp only [c];linarith only [h,masks.error_nonneg]
    have room:B+1≤r+(-c):=by dsimp only [c];linarith only [h]
    have sub:=far_to_single_hex masks r1 room
    rw [show r+(-c)+B+1=r by dsimp [c];ring] at sub
    exact mul_le_mul_of_nonneg_right (measureReal_mono (μ:=siteLaw critical) sub (measure_ne_top _ _))
      (Real.rpow_nonneg (by linarith only [h,masks.error_nonneg]) _)

theorem disk_input_of_DGLZ {D:ℝ→Set Site} {B d:ℝ} (masks:DiskMasks D B) (dpos:0<d)
    (law:Clock.Sharp (fun r=>(siteLaw critical).real (alternatingFaces (D r))) d) :
    Clock.DiskInput Clock.diskExit 0 d := by
  refine ⟨dpos,Filter.Eventually.of_forall (fun r=>?_),center_clock_of_single_hex masks law⟩
  simp only [add_zero,sub_zero,Subset.rfl,and_self]

#print axioms far_to_single_hex
#print axioms single_hex_to_near
#print axioms center_clock_of_single_hex
#print axioms disk_input_of_DGLZ
end KiwiLean.R404.Triangular.PhysicalArm
