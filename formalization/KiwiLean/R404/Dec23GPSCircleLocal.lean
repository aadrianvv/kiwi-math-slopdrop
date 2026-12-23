import KiwiLean.R404.Dec23GPSAreaCircle
import KiwiLean.R404.Dec23FiniteDualRead
/-! Localization and deterministic spatial rescaling of the original
GPS one-arm counting measure. A particle centered strictly inside the
annulus can be tested using only spins of a finite lattice disk; the
outer test is literally contact by a real occupied Voronoi hexagon. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal symmDiff Classical

def circleReadBoard (o:ℂ)(B:ℝ):Set Site:={z|dist (center z) o≤B+1}

theorem finite_circleReadBoard (o:ℂ)(B:ℝ):(circleReadBoard o B).Finite:=by
  apply (finite_euclideanDisk (B+‖o‖+2)).subset
  intro z hz
  change dist (center z) o≤B+1 at hz
  change euclideanRadius z<B+‖o‖+2
  have H:=dist_triangle (center z) o 0
  rw [dist_zero_right,dist_zero_right,center_norm] at H
  linarith only [hz,H]

theorem occupiedCircleGate_local (o:ℂ)(B:ℝ)(ω:Config){z:Site}(central:dist (center z) o≤B):
    occupiedCircleGate o B ω z ↔ ∃s:Site,Walk (openSites ω∩circleReadBoard o B) z s ∧ ∃w∈tile s,dist w o=B:=by
  constructor
  · rintro ⟨y,path,hit⟩
    have inside:z∈circleReadBoard o B:=by change dist (center z) o≤B+1;linarith only [central]
    rcases path.stay_or_first_exit inside with yes|⟨a,b,pre,edge,_,out⟩
    · exact ⟨y,yes,hit⟩
    · have step:=unit_distance (adjacent_symm edge)
      have tri:=dist_triangle (center b) (center a) o
      change ¬dist (center b) o≤B+1 at out
      exact tile_walk_hits_physical_circle central (by linarith only [lt_of_not_ge out,step,tri]) pre
  · rintro ⟨y,path,hit⟩
    exact ⟨y,path.mono inter_subset_left,hit⟩

theorem circle_gate_finite_spins (o:ℂ)(B:ℝ){z:Site}(central:dist (center z) o≤B)
    {ω ω':Config}(read:∀u∈circleReadBoard o B,ω u=ω' u):
    occupiedCircleGate o B ω z ↔ occupiedCircleGate o B ω' z:=by
  rw [occupiedCircleGate_local o B ω central,occupiedCircleGate_local o B ω' central]
  have Eq:openSites ω∩circleReadBoard o B=openSites ω'∩circleReadBoard o B:=by
    ext u
    change (ω u=true ∧ u∈_) ↔ (ω' u=true ∧ u∈_)
    by_cases h:u∈circleReadBoard o B
    · rw [read u h]
    · simp [h]
  rw [Eq]

/-- At every mesh (not just reciprocals of integers), the lattice gate is
the real rescaled GPS fixed circle. -/
theorem occupied_scaled_circle (a:ℂ)(b:ℝ){R:ℝ}(rp:0<R)(ω:Config)(z:Site):
    (∃s:Site,Walk (openSites ω) z s ∧ ∃w∈(fun w:ℂ=>R⁻¹ • w) '' tile s,dist w a=b) ↔
      occupiedCircleGate (R • a) (R*b) ω z:=by
  have scale (w:ℂ):dist (R⁻¹ • w) a=b ↔ dist w (R • a)=R*b:=by
    have Eq:dist w (R • a)=R*dist (R⁻¹ • w) a:=by
      conv_lhs => lhs;rw [←one_smul ℝ w,←mul_inv_cancel₀ rp.ne',←smul_smul]
      rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos rp]
    rw [Eq,mul_right_inj' rp.ne']
  constructor
  · rintro ⟨s,P,u,⟨w,wt,rfl⟩,hit⟩
    exact ⟨s,P,w,wt,(scale w).mp hit⟩
  · rintro ⟨s,P,w,wt,hit⟩
    exact ⟨s,P,R⁻¹ • w,⟨w,wt,rfl⟩,(scale w).mpr hit⟩

#print axioms circle_gate_finite_spins
#print axioms occupied_scaled_circle
end KiwiLean.R404.Triangular.RecordCross
end
