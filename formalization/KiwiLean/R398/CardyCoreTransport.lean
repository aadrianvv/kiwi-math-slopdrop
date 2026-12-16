import KiwiLean.R398.CardyCoreBoundary

/-!
# Transport to all three comparison lines

At the first anchor we use both adjacent open arcs, even though
the anchor itself is radial. At the fourth point we compare to the
marked midpoint itself. No boundary derivative of H is required.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site} {D : Pointed V} {dom : Domain V} {z : Triple}
  {F H : ℂ → ℂ} {ξ K J : ℝ}

theorem inner_closed {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    inner s t ∈ closedBall (0:ℂ) 1 :=
  closedBall_subset_closedBall (sub_le_self 1 hs.1.le) (inner_norm hs.2 t)

theorem BoundaryControl.on_arc (f : BoundaryControl D dom z F ξ K)
    (q : Budget ξ (radius V)) (track : Tracks D F H ξ J) (jp : 0 ≤ J) (kp : 0 ≤ K)
    (hz : Wide z) {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1)
    {d t : ℝ} (lo : shrinkage ξ (radius V) ≤ d) (hi : d ≤ inset ξ (radius V))
    (near : dist w (direction t) ≤ d) {i : ℕ} (a : Arc z i t) :
    ∃ r : ℝ, ‖H w-side i r‖ ≤ (J+4*K)*d^ξ := by
  obtain ⟨v,m,e,h⟩ := arc_mid D q hz a
  obtain ⟨r,val⟩ := f.lines i v m e
  exact ⟨r,val ▸ f.detour q track jp kp hw lo hi near h m e⟩

theorem BoundaryControl.transport (f : BoundaryControl D dom z F ξ K)
    (q : Budget ξ (radius V)) (track : Tracks D F H ξ J) (jp : 0 ≤ J) (kp : 0 ≤ K)
    (hz : Wide z) (mids : MidMarks D z) (reg : DiffContOnCl ℂ H (ball 0 1)) :
    Comparison z H (midQuad D dom z).prob (J+1)
      ((J+4*K)*radius V ^ (-sidePower ξ)) ((J+4*K)*radius V ^ (-innerPower ξ))
      (inset ξ (radius V)) := by
  rw [← q.shrink_pow,← q.inset_pow]
  have hs : inset ξ (radius V) ∈ Ioc (0:ℝ) 1 := ⟨q.sp,q.inset_one⟩
  have wh := inner_closed hs 0
  have near := (inner_dist q.sp.le 0).le
  have zero : direction (2*π) = direction 0 := by simpa only [zero_add] using periodic 0
  refine ⟨reg,fun _ hw => f.bound q track jp (sphere_subset_closedBall hw),?_,?_,?_,?_⟩
  · intro i t a
    exact f.on_arc q track jp kp hz (mem_circle t) le_rfl q.shrink_le
      (by rw [dist_self];exact q.dp.le) a
  · have a : Arc z 0 (2*π) := Or.inr (Or.inr ⟨rfl,right_mem_Icc.mpr hz.sep.right.le⟩)
    exact f.on_arc q track jp kp hz wh q.shrink_le le_rfl (by rw [zero];exact near) a
  · have a : Arc z 1 0 := Or.inl ⟨rfl,left_mem_Icc.mpr hz.sep.left.le⟩
    exact f.on_arc q track jp kp hz wh q.shrink_le le_rfl near a
  · have a : OpenArc z 0 (z 2) := Or.inr (Or.inr ⟨rfl,hz.ordered⟩)
    rw [← f.fourth]
    exact f.detour q track jp kp (inner_closed hs (z 2)) q.shrink_le le_rfl
      (inner_dist q.sp.le (z 2)).le (by rw [sub_self,abs_zero];exact q.dp.le) (mids.2 2) a

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
