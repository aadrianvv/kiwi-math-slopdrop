import KiwiLean.R404.Dec26RankedRoadActualFloor

/-! Probability of the actual ranked ring condition, not of its four-road
subevent, is a genuine probability. The single extra unit keeps the colour
of each first exit. No uniform bound on the number of paths is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock KiwiLean.R398.Arm
open scoped Classical

private def copy_actual_routes {R:ℝ}{s:ℕ}{u v:Config}(A:ActualDiskRoutes R s u)
    (same:Set.EqOn u v {z|euclideanRadius z<R+1}):ActualDiskRoutes R s v where
  first:=A.first
  start:=A.start
  last:=A.last
  exit:=A.exit
  trace:=A.trace
  rim:=A.rim
  path:=A.path
  off:=A.off
  sub:=A.sub
  color:=by
    intro i z hz
    have old:euclideanRadius z<R:=(A.sub i hz).1
    exact (same (show euclideanRadius z<R+1 by linarith)).symm.trans (A.color i z hz)
  edge:=A.edge
  far:=A.far
  lastColor:=by
    intro i
    have old:euclideanRadius (A.last i)<R:=(A.sub i (A.path i).target_mem).1
    have bound:=adjacent_euclideanRadius_le (A.edge i)
    exact (same (show euclideanRadius (A.exit i)<R+1 by linarith)).symm.trans (A.lastColor i)
  distinct:=A.distinct
  cyclic:=A.cyclic

theorem actual_disk_routes_reads (R:ℝ)(s:ℕ):ReadsColors {z|euclideanRadius z<R+1}
    {u|Nonempty (ActualDiskRoutes R s u)}:=by
  intro u v same
  exact ⟨fun ⟨a⟩=>⟨copy_actual_routes a same⟩,fun ⟨b⟩=>⟨copy_actual_routes b same.symm⟩⟩

theorem measurable_actual_rings (R:ℝ)(s:ℕ)(A:Finset Site):MeasurableSet (genuineDiskRings R s A):=by
  have eqn:genuineDiskRings R s A=⋂i∈A,shiftConfig i ⁻¹' {u|Nonempty (ActualDiskRoutes R s u)}:=by
    ext x; simp [genuineDiskRings]
  rw [eqn]
  exact MeasurableSet.biInter A.countable_toSet fun i _=>
    (measurePreserving_shiftConfig critical i).measurable ((actual_disk_routes_reads R s).measurableSet (finite_euclideanDisk _))

#print axioms measurable_actual_rings
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
