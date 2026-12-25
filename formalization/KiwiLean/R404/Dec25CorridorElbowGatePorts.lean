import KiwiLean.R404.Dec25CorridorElbowComponentPanel
import KiwiLean.R404.Dec25CorridorSnappedElbow

/-! No separate assumption about microscopic portal boxes survives.
For an active gate, the true clearance in the elbow frame forces its
box to lie entirely in or entirely out of each straight child.
For an old port the integer clipping rule handles equality strata. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Filter Set MeasureTheory KiwiLean.R404.GPSRoom
open scoped Topology Classical

theorem SnapPort.readable_elbow (P U:SnapPort)(k l:SnapCut)(q:Quadrant)(side:Bool)
    (R:ℕ→ℝ)(rp:∀n,0 < R n)(inf:Tendsto R atTop atTop)
    (x y:ℕ→ℝ→ℤ)(cx:∀a,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (cy:∀a,Tendsto (fun n=>(y n a:ℝ)/R n) atTop (𝓝 a)):
    ReadablePort R (P.digitize x y)
      (fun n=>elbowRect (U.digitize x y n) (k.value x n,l.value y n) q side):=
  ⟨⟨P.lower,P.upper,P.limits R inf x y cx cy⟩,P.clip_elbow U k l q side R rp inf x y cx cy⟩

theorem elbow_gate_readable {N:ℕ}(R:ℕ→ℝ)
    (U:ℕ→Rect)(c:ℕ→Site)(q:Quadrant)(P Q:ℕ→Set Site)(T:ℕ→Bool→Finset ℤ)(base:ℕ→Bool→ℤ)
    (r h H:ℕ→ℕ)(i:Bool×Fin N)(b:Bool){a:ℝ×ℝ}{d:ℝ}
    (frame:∀ᶠ n in atTop,ElbowFrame (U n) (c n) q (T n) (base n) (r n) (h n) (H n) N (P n) (Q n))
    (fixD:∀ᶠ n in atTop,FixedBy (T n false) (T n true) (elbowRect (U n) (c n) q b).sites)
    (active:∀ᶠ n in atTop,crossActive (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) (r n+(h n+1)+2)
       (elbowExtra (T n) (c n) q (3*(h n+1))) (elbowBaseDomain (U n) (c n) q) i)
    (rr:Tendsto (fun n=>(r n:ℝ)/R n) atTop (𝓝 d))
    (center:ℕ→Site)(ceq:∀n,center n=crossCenter (elbowLevels (c n) q (3*(h n+1))) (base n) (r n) i)
    (cx:Tendsto (fun n=>((center n).1:ℝ)/R n) atTop (𝓝 a.1))
    (cy:Tendsto (fun n=>((center n).2:ℝ)/R n) atTop (𝓝 a.2))
    (inside:∃p:Prop,∀ᶠ n in atTop,center n∈(elbowRect (U n) (c n) q b).sites ↔ p):
    ReadablePort R (fun n=>Rect.box (center n) (r n)) (fun n=>elbowRect (U n) (c n) q b):=by
  obtain ⟨p,hp⟩:=inside
  refine ⟨⟨_,_,box_port_limits R center r cx cy rr⟩,?_⟩
  apply stable_clip_from_center _ center r (fun n=>r n+(h n+1)+2) (fun n=>T n false) (fun n=>T n true)
    (Eventually.of_forall (fun n=>by omega)) fixD _ p hp
  filter_upwards [frame,active] with n f good
  rw [ceq n]
  exact cross_clear_limited (fun b=>Finset.subset_insert _ _) f.clear i good.2

theorem elbow_domain_center {D:ℕ→Rect}{c w:ℕ→Site}{q:Quadrant}
    (hit:∀b:Bool,∃h:Prop,∀ᶠ n in atTop,w n∈(elbowRect (D n) (c n) q b).sites ↔ h):
    ∃p:Prop,∀ᶠ n in atTop,w n∈elbowBaseDomain (D n) (c n) q ↔ p:=by
  obtain ⟨a,ha⟩:=hit false
  obtain ⟨b,hb⟩:=hit true
  refine ⟨a∨b,?_⟩
  filter_upwards [ha,hb] with n h k
  rw [elbow_rect_sites] at h k
  change _ ∧ (_ ∨ _) ↔ _
  exact and_or_left.trans (or_congr h k)

#print axioms SnapPort.readable_elbow
#print axioms elbow_gate_readable
#print axioms elbow_domain_center
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
