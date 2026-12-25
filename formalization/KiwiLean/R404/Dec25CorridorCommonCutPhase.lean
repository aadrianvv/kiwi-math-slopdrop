import KiwiLean.R404.Dec25CorridorStableRowLabels
import KiwiLean.R404.Dec25CorridorLatchedScale

/-! A single phase works for all future levels of the approximation,
both directions, and every row index, even though the displaced corner
is itself a moving forbidden coordinate. No independent phases per mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Filter Set
open scoped Topology Classical

theorem single_cut_phase {I:Type*}[Countable I]
    (x:ℕ→I→ℝ)(p w:ℕ→ℝ){l r:ℝ}(lr:l<r):
    ∃a∈Ioo l r,∀m j:ℕ,∀i:I,let t:=a+(j:ℝ)*p m
      x m i≠t ∧ x m i≠t-w m ∧ t+w m≠x m i:=by
  let val:ℕ×I×Fin 3→ℝ:=fun h=>x h.1 h.2.1+
    (if h.2.2=1 then w h.1 else if h.2.2=2 then -w h.1 else 0)
  obtain ⟨a,ok,miss⟩:=regular_row_origin val (fun m j=>(j:ℝ)*p m) lr
  refine ⟨a,ok,?_⟩
  intro m j i
  have h0:=miss m j (m,i,0)
  have h1:=miss m j (m,i,1)
  have h2:=miss m j (m,i,2)
  dsimp only [val] at h0 h1 h2
  norm_num at h0 h1 h2
  refine ⟨Ne.symm h0,fun eq=>h1 (by linarith),fun eq=>h2 (by linarith)⟩

theorem displaced_not_level {I:Type*}[Finite I] (v:I→ℝ)(z:ℝ)(f:Bool):
    ∀ᶠ m:ℕ in atTop,∀i,latchSlope z f m≠v i:=by
  filter_upwards [latch_slope_clear v z f] with m gap i h
  have bad:=gap i
  rw [h,sub_self,abs_zero] at bad
  exact (not_lt_of_ge (add_nonneg (by positivity) (by positivity))) bad

#print axioms single_cut_phase
#print axioms displaced_not_level
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
