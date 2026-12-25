import KiwiLean.R404.Dec25CorridorOrderedArms

/-! The ordered four arms, though stated as arbitrary finite walks in
the plane, are a finite cylinder reading no colour behind the inner
boundary. All four contacts and their cyclic order are preserved by
stopping at the first Euclidean exit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock MeasureTheory
open scoped Classical

def orderedDisk (R:ℝ)(s:ℕ):Set Config:={u|Nonempty (InnerOrdered s {q|R≤euclideanRadius q} u)}

private theorem outer_stop {R:ℝ}{U:Set Site}{x y:Site}(h:Walk U x y)(low:euclideanRadius x<R)
    (hi:R≤euclideanRadius y):∃t,R≤euclideanRadius t ∧
        Walk (U∩{q|euclideanRadius q<R+2}) x t:=by
  rcases h.stay_or_first_exit (D:={q|euclideanRadius q<R}) low with full|⟨a,t,path,adj,mem,out⟩
  · exact (hi.not_gt (show euclideanRadius y<R from full.target_mem.2)).elim
  have far:R≤euclideanRadius t:=not_lt.mp out
  have little:euclideanRadius a<R:=path.target_mem.2
  have top:euclideanRadius t<R+2:=by linarith only [adjacent_euclideanRadius_le adj,little]
  exact ⟨t,far,(path.mono (inter_subset_inter Subset.rfl (fun q hq=>(show euclideanRadius q<R from hq).trans
    (by linarith)))).tail adj ⟨mem,top⟩⟩

theorem ordered_reads {R:ℝ}{s:ℕ}(wide:2*((s:ℝ)+1)<R) :
    ReadsColors ({q|euclideanRadius q<R+2}\boxAround 0 s) (orderedDisk R s):=by
  have go {u v:Config}(eq:EqOn u v ({q|euclideanRadius q<R+2}\boxAround 0 s))
      (yes:u∈orderedDisk R s):v∈orderedDisk R s:=by
    obtain ⟨A⟩:=yes
    refine ⟨⟨A.phase,A.start,A.rim,A.order,fun i=>A.trace i∩{q|euclideanRadius q<R+2},
      fun i j n=>(A.off n).mono inter_subset_left inter_subset_left,?_,?_⟩⟩
    · intro i q h
      obtain ⟨out,c⟩:=A.color i q h.1
      exact ⟨out,(eq ⟨h.2,out⟩).symm.trans c⟩
    · intro i
      obtain ⟨y,hy,path⟩:=A.walk i
      have m:=euclideanRadius_le_two_latticeDist_zero (A.start i)
      rw [A.rim] at m
      push_cast at m
      exact outer_stop path (by linarith only [m,wide]) hy
  intro u v eq
  exact ⟨go eq,go eq.symm⟩

theorem ordered_measurable {R:ℝ}{s:ℕ}(wide:2*((s:ℝ)+1)<R):MeasurableSet (orderedDisk R s):=
  (ordered_reads wide).measurableSet ((finite_euclideanDisk _).subset sdiff_subset)

#print axioms ordered_reads
#print axioms ordered_measurable
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end
