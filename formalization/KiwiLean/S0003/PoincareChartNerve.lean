import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.Connected.Clopen
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic
/-! Genuine finite cover geometry: the nerve of any nonempty open
chart cover of a connected manifold is connected. Every edge has
positive volume, hence a single positive floor for all finitely many
overlaps. Neither connectedness of an artificial index graph nor its
edge mass is taken as a Poincaré hypothesis. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Set SimpleGraph
variable {X ι:Type*} [TopologicalSpace X]

def chartNerve (U:ι→Set X):SimpleGraph ι where
  Adj i j := i≠j ∧ (U i∩U j).Nonempty
  symm:=⟨fun _ _ h=>⟨h.1.symm,by simpa only [inter_comm] using h.2⟩⟩
  loopless:=⟨fun _ h=>h.1 rfl⟩

theorem chart_nerve_connected [PreconnectedSpace X] (U:ι→Set X) (op:∀i,IsOpen (U i))
    (nz:∀i,(U i).Nonempty) (cov:∀x,∃i,x∈U i) (i j:ι):(chartNerve U).Reachable i j:=by
  classical
  let G:=chartNerve U
  let A:=⋃k:ι,⋃(_ :G.Reachable i k),U k
  let B:=⋃k:ι,⋃(_ :¬G.Reachable i k),U k
  have oa:IsOpen A:=isOpen_iUnion (fun k=>isOpen_iUnion (fun _=>op k))
  have ob:IsOpen B:=isOpen_iUnion (fun k=>isOpen_iUnion (fun _=>op k))
  have share {x:X} {u w:ι} (xu:x∈U u) (xw:x∈U w):G.Reachable u w:=by
    by_cases h:u=w
    · exact h ▸ Reachable.refl _
    · exact (show G.Adj u w from ⟨h,x,xu,xw⟩).reachable
  have complementary:Aᶜ=B:=by
    ext x;constructor
    · intro h
      obtain ⟨k,hk⟩:=cov x
      exact mem_iUnion₂.mpr ⟨k,(fun reach=>h (mem_iUnion₂.mpr ⟨k,reach,hk⟩)),hk⟩
    · intro hb ha
      obtain ⟨u,ru,xu⟩:=mem_iUnion₂.mp ha
      obtain ⟨w,rw,xw⟩:=mem_iUnion₂.mp hb
      exact rw (ru.trans (share xu xw))
  have ca:IsClosed A:=isOpen_compl_iff.mp (complementary.symm ▸ ob)
  have ne:A.Nonempty:=by
    obtain ⟨x,hx⟩:=nz i
    exact ⟨x,mem_iUnion₂.mpr ⟨i,Reachable.refl _,hx⟩⟩
  have au:=IsClopen.eq_univ (show IsClopen A from ⟨ca,oa⟩) ne
  obtain ⟨x,xj⟩:=nz j
  have xa:x∈A:=au.symm ▸ mem_univ x
  obtain ⟨k,rk,xk⟩:=mem_iUnion₂.mp xa
  exact rk.trans (share xk xj)

theorem finite_overlap_volume [MeasurableSpace X] (ν:Measure X) [IsFiniteMeasure ν] [Measure.IsOpenPosMeasure ν]
    [Fintype ι] (U:ι→Set X) (op:∀i,IsOpen (U i)):
    ∃m:ℝ,0<m ∧ ∀i j,(chartNerve U).Adj i j→m≤ν.real (U i∩U j) := by
  classical
  let S:Finset (ι×ι):=Finset.univ.filter (fun z=>(chartNerve U).Adj z.1 z.2)
  let f:=fun z:ι×ι=>ν.real (U z.1∩U z.2)
  by_cases ne:S.Nonempty
  · have one (z:ι×ι) (hz:z∈S):0<f z:=by
      have h:(chartNerve U).Adj z.1 z.2:=(Finset.mem_filter.mp hz).2
      exact ENNReal.toReal_pos ((op z.1).inter (op z.2) |>.measure_pos ν h.2).ne' (measure_ne_top _ _)
    obtain ⟨z,hz,he⟩:=Finset.exists_mem_eq_inf' ne f
    refine ⟨S.inf' ne f,he.symm ▸ one z hz,?_⟩
    intro i j ij
    exact Finset.inf'_le _ (show (i,j)∈S from Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩)
  · refine ⟨1,one_pos,?_⟩
    intro i j ij
    exact (ne ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,ij⟩⟩).elim

#print axioms chart_nerve_connected
#print axioms finite_overlap_volume
end KiwiLean.S0003
