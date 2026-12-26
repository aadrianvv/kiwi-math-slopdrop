import KiwiLean.R404.Dec26FlatTrace

/-! Original, finite observation: if every pair of physical seam reads
belongs to one chart arc, its angular width cannot even have a subsequence
tending to zero.  The width itself and its start angle need not converge. -/
namespace KiwiLean.R404.Triangular.Drive.FlatTrace
open Set Filter Metric
open scoped Topology
noncomputable section

theorem finite_arc_width_floor {f : ℂ → ℂ} {r : ℝ} (rp : 0<r)
    (cont : ContinuousOn f (ball 0 r ∩ {z | 0 ≤ z.im}))
    (holo : ∀ z∈ball (0:ℂ) r, 0<z.im → DifferentiableAt ℂ f z)
    (interior : ∀ z∈ball (0:ℂ) r, 0<z.im → ‖f z‖<1)
    (unit : ‖f 0‖=1) {read : ℕ→ℂ→ℂ} {width : ℕ→ℝ}
    (trace : ∀ z∈ball (0:ℂ) r, z.im=0 → Tendsto (fun n => read n z) atTop (𝓝 (f z)))
    (span : ∀ z∈ball (0:ℂ) r, z.im=0 → ∀ᶠ n in atTop, dist (read n z) (read n 0) ≤ width n) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ n in atTop, δ ≤ width n := by
  obtain ⟨z,mem,im,ne⟩ := no_unit_flat_wall rp unit cont holo interior
  let δ := dist (f z) (f 0)/2
  have pos := dist_pos.mpr ne
  have floor : δ<dist (f z) (f 0) := half_lt_self pos
  have conv := (trace z mem im).dist (trace 0 (mem_ball_self rp) Complex.zero_im)
  refine ⟨δ,half_pos pos,?_⟩
  filter_upwards [conv.eventually_const_lt floor,span z mem im] with n a b
  exact a.le.trans b

#print axioms finite_arc_width_floor
end
end KiwiLean.R404.Triangular.Drive.FlatTrace

