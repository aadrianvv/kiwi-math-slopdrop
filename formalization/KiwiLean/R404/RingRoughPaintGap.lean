import KiwiLean.R404.RingRoughPaintShore

/-! The gate matrix has no bounded-distance contacts at any fixed
subdivision once the doubled paint radius satisfies clearance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {e γ δ a : ℝ} {k m : ℕ} {y : Tuple k}

theorem gate_rate (ap : 0 < a) (mp : 4 ≤ m) :
    Slope (fun n => (gateWidth a m n:ℤ)) (a/(32*m)) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  simpa only [thickness,div_mul_eq_mul_div,gateWidth] using
    thickness_rate (show 0 < a/(32*m) by positivity)

theorem shell_rich (ap : 0 < a) (ae : 3*a ≤ e) (dp : 0 < δ) (small : δ ≤ a/2)
    (mp : 4 ≤ m) (b : shellsClear e γ (2*δ) a y m)
    (j : Fin k) (idx : GateIndex (32*m)) (pair : Bank k × Bank k) (ne : pair.1 ≠ pair.2) :
    Rich (shell e γ δ a y j m idx pair) := by
  intro K near
  have gap := ((thickness_rate dp).add (1+K)).order (thickness_rate (show 0 < 2*δ by positivity))
    (by linarith)
  have pos : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have lim : Tendsto (gateWidth a m) atTop atTop := by
    simpa only [gateWidth,Function.comp_def,div_mul_eq_mul_div] using!
      tendsto_nat_floor_atTop.comp (mesh_big.const_mul_atTop (show 0 < a/(32*m) by positivity))
  obtain ⟨n,ok,clear,slack,fine,x,⟨_,hx⟩,z,⟨_,hz⟩,le⟩ :=
    ((gate_scales ap ae small dp mp).and (b.and (gap.and
      ((lim.eventually (eventually_gt_atTop K)).and near)))).exists
  have wide : thickness δ n+1+K ≤ thickness (2*δ) n := by omega
  simp only [shell,outsideProbe,target_exact,sites_remove,sites_box,sites_move,start_exact,
    finish_exact] at hx hz
  exact (terminal_gap ok.1 clear wide (by omega) (Nat.mul_le_mul_right _ mp)
    fine idx j _ _ ne hx hz le).elim

#print axioms shell_rich
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
