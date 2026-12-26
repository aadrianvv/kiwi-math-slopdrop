import KiwiLean.R404.QuadPower

/-! Cardy convergence with moving marks. The approximating
domains need no shape control, provided their radii diverge
and the four arcs have a limiting angular configuration. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {z : Triple}

theorem Spaced.uniform (w : Spaced z) {ε : ℝ} (ep : 0 < ε) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ {V : Set Site} (dom : Domain V) (D : Pointed V),
      R ≤ radius V → ∀ u : Triple, dist u z < δ → |(D.quad dom u).prob-Phi z| < ε := by
  obtain ⟨K,β,M,_,bp,estimate⟩ := wide_midpoint
  have tend : Tendsto (fun m : ℝ => K*m^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop bp).const_mul K
  have cont := (Phi_smooth w.wide.chart_mem).continuousAt
  obtain ⟨r,rp,within⟩ := Metric.eventually_nhds_iff.mp
    (w.around.and (cont.eventually (Metric.ball_mem_nhds _ (half_pos ep))))
  have mesh : Tendsto (fun m : ℝ => 10*(tileConstant*m^(-holder))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul 10
  obtain ⟨R,large⟩ := eventually_atTop.mp ((tend.eventually (gt_mem_nhds (half_pos ep))).and
    ((mesh.eventually (gt_mem_nhds (half_pos rp))).and ((eventually_ge_atTop M).and
      (eventually_gt_atTop 0))))
  refine ⟨R,r/2,half_pos rp,?_⟩
  intro V dom D hi u hu
  obtain ⟨sm,small,top,pos⟩ := large _ hi
  let a := tileConstant*radius V ^ (-holder)
  have ap : 0 < a := mul_pos tileConstant_pos (Real.rpow_pos_of_pos pos _)
  have cmp (q : Shifted D u a) :
      |(midQuad (D.repoint q.a) dom q.offsets).prob-Phi z| < ε := by
    have low : dist q.offsets u < r/2 := by rw [dist_eq_norm];exact (q.near ap).trans_lt small
    obtain ⟨wide,close⟩ := within (y:=q.offsets)
      ((dist_triangle _ u _).trans_lt (by linarith))
    rw [Real.dist_eq] at close
    exact (abs_sub_le _ (Phi q.offsets) _).trans_lt
      ((add_lt_add ((estimate dom _ top _ q.marks wide).trans_lt sm) close).trans_eq
        (add_halves ε))
  obtain ⟨⟨q,left⟩,⟨p,right⟩⟩ := bracket dom D.toDiskMap.power_mesh ap
    (within (hu.trans (half_lt_self rp))).1
  rw [abs_lt]
  exact ⟨lt_of_lt_of_le (abs_lt.mp (cmp q)).1 (sub_le_sub left le_rfl),
    lt_of_le_of_lt (sub_le_sub right le_rfl) (abs_lt.mp (cmp p)).2⟩

#print axioms Spaced.uniform

end
end KiwiLean.R404.Triangular.QuadLimit
