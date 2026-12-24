import KiwiLean.R398.CardySurvey

/-!
# From fresh crossing tests to one scalar moment equation

Only the initial and final crossing probabilities need a quantitative
approximation. The intermediate steps enter through pathwise crossing
preservation. All moments are unnormalized on the history cell.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

structure Lift (B₀ : Block) (ε K A : ℝ) (w : Config → ℝ) : Prop where
  gap : ε ≤ 2*π-B₀.start.angle
  jump : ∀ ω ∈ B₀.cell, Jump (mesh ε) K B₀.start (B₀.next ω)
  integrable : IntegrableOn w B₀.cell (siteLaw critical)
  second_int : IntegrableOn (fun ω => w ω ^ 2) B₀.cell (siteLaw critical)
  tip : ∀ ω ∈ B₀.cell, |w ω| ≤ 2*mesh ε
  stop : ∀ ω ∈ B₀.cell, mesh ε ^ 2 ≤ w ω ^ 2 + dt B₀.start (B₀.next ω)
  left : B₀.start.angle ≤ 2*K*mesh ε → ∀ ω ∈ B₀.cell, w ω ≤ dx B₀.start (B₀.next ω)
  shift : 2*K*mesh ε ≤ B₀.start.angle → ∀ ω ∈ B₀.cell,
    |centered B₀.start (B₀.next ω) - w ω| * distEnd B₀.start.angle ^ 2 ≤
      A * mesh ε * dt B₀.start (B₀.next ω)

structure Observed {B₀ : Block} (S : Survey B₀) (p : Triple) (u A : ℝ) (w : Config → ℝ) : Prop where
  close : ‖S.start.offsets-p‖ ≤ A*u^3
  move : ∀ ω ∈ B₀.cell, Move S.start.offsets (S.final ω).offsets
    (w ω) (dt B₀.start (B₀.next ω)) u A
  start : |S.start.prob - Phi S.start.offsets| ≤ A*u^3
  last : ∀ ω ∈ B₀.cell, |(S.final ω).prob - Phi (S.final ω).offsets| ≤ A*u^3

def defect (B₀ : Block) (w : Config → ℝ) :=
  B₀.total (fun ω => w ω ^ 2) - 6*B₀.time

def innovation (B₀ : Block) (w : Config → ℝ) (ω : Config) :=
  w ω ^ 2 - 6*dt B₀.start (B₀.next ω)

namespace Lift

variable {B₀ : Block} {ε K A : ℝ} {w : Config → ℝ} (h : Lift B₀ ε K A w)
include h

theorem innovation_int (test : B₀.Testable) :
    IntegrableOn (innovation B₀ w) B₀.cell (siteLaw critical) :=
  h.second_int.sub ((test.2.2 (dt B₀.start)).const_mul 6)

theorem innovation_total (test : B₀.Testable) :
    B₀.total (innovation B₀ w) = defect B₀ w := by
  rw [Block.total]
  unfold innovation
  rw [integral_sub h.second_int ((test.2.2 (dt B₀.start)).const_mul 6),integral_const_mul]
  rfl

theorem linear_total (test : B₀.Testable) (z : Triple) :
    B₀.total (fun ω => Phi z + a z * (w ω + k z * innovation B₀ w ω)) =
      B₀.mass * Phi z + a z * (B₀.total w + k z * defect B₀ w) := by
  have i := h.innovation_int test
  have s : IntegrableOn (fun ω => w ω + k z * innovation B₀ w ω) B₀.cell (siteLaw critical) :=
    h.integrable.add (i.const_mul (k z))
  rw [Block.total,integral_add (integrable_const _) (s.const_mul (a z)),setIntegral_const,
    smul_eq_mul,integral_const_mul,integral_add h.integrable (i.const_mul (k z)),
    integral_const_mul,← h.innovation_total test]
  rfl

end Lift

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
