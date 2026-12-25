import KiwiLean.R404.Dec25CorridorArmShift
import KiwiLean.R404.Dec25CorridorDiskRadialCore

/-! The unusual outer graph-pairing predicate in the ranked ring is
not required in an ordinary annular observation. The reduction holds
for a translated, enlarged inner hole and a shifted, smaller outer
disk, on the very same colored configuration. In particular open/closed
and rounded spatial approximations can be sandwiched without assuming
that all four boundary contacts initially occur away from corners. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock Rim Nolin Nolin.Gates
open scoped Classical

private theorem radius_shift_cost (c z:Site):euclideanRadius z≤euclideanRadius c+euclideanRadius (-c+z):=by
  change ‖equilateral z‖≤‖equilateral c‖+‖equilateral (-c+z)‖
  calc
    ‖equilateral z‖=‖equilateral c+equilateral (-c+z)‖:=by rw [←equilateral_add,add_neg_cancel_left]
    _≤_:=norm_add_le .. 

theorem radial_shifted_ordered {s t:ℕ}{R S:ℝ}{u:Config}(c:Site)
    (tp:1≤t)(inside_hole:s+latticeDist 0 c≤t)
    (room:2*((t:ℝ)+1+latticeDist 0 c)+1<R)(outer:S+euclideanRadius c≤R)
    (present:u∈radial R s):
    Nonempty (InnerOrdered t (diskExit S) (shiftConfig c u)):=by
  obtain ⟨A⟩:=present
  have bound {z:Site}(h:latticeDist c z≤t+1):euclideanRadius z≤2*((t:ℝ)+1+latticeDist 0 c):=by
    have le: latticeDist 0 z≤latticeDist 0 c+(t+1):=(latticeDist_triangle 0 c z).trans (Nat.add_le_add_left h _)
    have rr:(latticeDist 0 z:ℝ)≤latticeDist 0 c+((t:ℝ)+1):=by exact_mod_cast le
    linarith only [euclideanRadius_le_two_latticeDist_zero z,rr]
  refine shifted_tails (D:=inside R) (P:=A.trace) (p:=A.start) (q:=A.last) (e:=A.exit)
      c tp (fun z hz=>(bound hz).trans_lt (by linarith)) ?_ ?_ A.path A.off
      (fun i z h=>(A.sub i h).1) A.color A.edge (fun i=>(A.far i).not_gt) ?_
      A.lastColor A.distinct A.cyclic
  · intro i
    have h:=latticeDist_triangle c 0 (A.start i)
    rw [latticeDist_comm c 0,A.rim] at h
    omega
  · intro i
    by_contra! h
    linarith only [A.far i,adjacent_euclideanRadius_le (A.edge i),bound h,room]
  · intro i
    change S≤euclideanRadius (-c+A.exit i)
    linarith only [radius_shift_cost c (A.exit i),outer,A.far i]

theorem radial_gives_ordered {s:ℕ}{R:ℝ}{u:Config}(sp:1≤s)(room:2*((s:ℝ)+3)<R)
    (present:u∈radial R s):Nonempty (InnerOrdered s (diskExit R) u):=by
  have z:latticeDist (0:Site) 0=0:=latticeDist_self _
  have f:shiftConfig (0:Site) u=u:=by funext x;simp [shiftConfig]
  simpa only [f] using radial_shifted_ordered 0 sp (by rw [z];omega) (by rw [z];push_cast;linarith)
    (by rw [euclideanRadius_zero,add_zero]) present

#print axioms radial_shifted_ordered
#print axioms radial_gives_ordered
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

