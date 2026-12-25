import KiwiLean.R404.Dec25CorridorFaceToFace
import KiwiLean.R404.Dec25CorridorArmPixelization

/-! Exact samplewise geometric formulation of the ordinary four-arm
read. On the forward side the four compact curves have disjoint positive
width neighborhoods. Conversely the outside hexes play no color role,
and geometric separation is only relevant for two arms of the same
color. No topology or probability limit is postulated here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock GPSQuad Metric
open scoped Classical Topology

structure PhysicalFour (R:ℝ)(s:ℕ)(O:Set Site)(u:Config) where
  phase:Bool
  start:Fin 4→Site
  stop:Fin 4→Site
  nextIn:Fin 4→Site
  nextOut:Fin 4→Site
  inside:∀i,nextIn i∈boxAround 0 s
  outside:∀i,nextOut i∉O
  enter:∀i,adjacent (start i) (nextIn i)
  leave:∀i,adjacent (stop i) (nextOut i)
  order:StrictMono (fun i=>Nolin.rimKey (s+1) (start i))
  trace:Fin 4→Set GPSPlane.Plane
  cells:Fin 4→Set Site
  compact:∀i,IsCompact (trace i)
  connected:∀i,IsPreconnected (trace i)
  source:∀i,midpoint ℝ (scaled R (start i)) (scaled R (nextIn i))∈trace i
  sink:∀i,midpoint ℝ (scaled R (stop i)) (scaled R (nextOut i))∈trace i
  carried:∀i,trace i⊆⋃z∈cells i,tile R z
  legal:∀i z,z∈cells i→z∈O ∧ z∉boxAround 0 s ∧ u z=parityColor phase i
  same:∀i j,i≠j → parityColor phase i=parityColor phase j →
       Disjoint (touched R (trace i) (cells i)) (touched R (trace j) (cells j))
  clearance:∃δ:ℝ,0 < δ ∧ Pairwise (fun i j=>Disjoint (cthickening δ (trace i)) (cthickening δ (trace j)))

theorem literal_iff_physical_four {R:ℝ}(rp:0 < R){s:ℕ}{O:Set Site}{u:Config}:
    u∈literalAnnulus O s ↔ Nonempty (PhysicalFour R s O u):=by
  constructor
  · rintro ⟨A⟩
    obtain ⟨a,b,P,inn,out,carried,tubes⟩:=whole_face_paths rp A
    choose x xx ax ae _ using inn
    choose y yy by' be _ using out
    refine ⟨{
      phase:=A.phase, start:=A.start, stop:=A.stop, nextIn:=x, nextOut:=y, inside:=xx, outside:=yy,
      enter:=ax, leave:=by', order:=A.cyclic, trace:=fun i=>range (P i),
      cells:=fun i=>{z|z∈(A.path i).support},compact:=fun i=>isCompact_range (P i).continuous,
      connected:=fun i=>isPreconnected_range (P i).continuous,
      source:=fun i=>⟨0,(P i).source.trans ((ae i).trans (drawn_midpoint ..))⟩,
      sink:=fun i=>⟨1,(P i).target.trans ((be i).trans (drawn_midpoint ..))⟩,
      carried:=?_,legal:=A.covered,same:=?_,clearance:=tubes}⟩
    · rintro i z ⟨t,rfl⟩
      obtain ⟨v,hv,loc,_⟩:=carried i t
      exact mem_iUnion₂.mpr ⟨v,hv,loc⟩
    intro i j ij _
    exact (A.apart ij).mono (fun _ x=>x.1) (fun _ x=>x.1)
  rintro ⟨A⟩
  exact faces_of_compact_carriers rp A.start A.stop A.nextIn A.nextOut A.trace A.cells A.inside A.outside
    A.enter A.leave A.order A.legal A.source A.sink A.compact A.connected A.carried A.same

#print axioms literal_iff_physical_four
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
