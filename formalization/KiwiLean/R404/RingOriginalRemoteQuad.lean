import KiwiLean.R404.RingOriginalFourMarks
import KiwiLean.R398.PeelGap
/-! # A single genuine remote denominator-window quadrilateral at *every* sufficiently fine mesh
The four exposed corners, their three true angular gaps, physical positions,
and conformal-radius normalization all hold for the same board. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem original_remote_quadrilateral (charts:DomainCharts) {V:Set Site} (D:Pointed V) (dom:Domain V)
    (b:Triple) {α e:ℝ} (one:1<α) (two:α<2) (pos:0<e)
    (gp:∀k,4*e<b k ∧ b k<2*π-4*e) (g01:8*e<b 1-b 0) (g12:8*e<b 2-b 1):
    ∀ᶠ t:ℝ in 𝓝[<] 1,∀ᶠ M:ℝ in atTop,
      let c:=replicaMagnification D.toDiskMap t α M;let W:=replicaBoard D.toDiskMap t c
      Domain W ∧ M≤radius W ∧ radius W<2*M ∧ |radius W/M-α|<e ∧
        ∃ (P:Pointed W) (a:Triple),Corner (P.edge 0) ∧ Tagged P a ∧ ‖a-b‖≤4*e ∧
          dist ((c:ℂ)⁻¹*P.edge 0) (D.edge 0)<e ∧ ∀k,dist ((c:ℂ)⁻¹*P.edge (a k)) (D.edge (b k))<e :=by
  filter_upwards [original_marks_at_prescribed_scale D.toDiskMap dom one two pos] with t test
  filter_upwards [test] with M pass
  obtain ⟨dw,lo,hi,scale,marks⟩:=pass
  obtain ⟨J⟩:=charts _ dw
  exact ⟨dw,lo,hi,scale,true_original_four_marks D J b gp g01 g12 (marks J)⟩
#print axioms original_remote_quadrilateral
end KiwiLean.R398.Arm.Transform.Stop.Peel
