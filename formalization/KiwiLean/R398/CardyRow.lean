import KiwiLean.R398.CardyObserved

/-!
# One observed triple bounds one linear combination of tip moments
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def rowBound (p : Triple) (A J : ℝ) := (J+2*A) / (|a p|/2)

theorem rowBound_pos {p : Triple} (h : p ∈ chart) {A J : ℝ} (ap : 0 ≤ A) (jp : 0 < J) :
    0 < rowBound p A J := by
  have v := abs_pos.mpr (a_neg h).ne
  unfold rowBound
  positivity

namespace Observed

variable {B₀ : Block} {S : Survey B₀} {p : Triple} {ε K A δ J : ℝ} {w : Config → ℝ}
  (obs : Observed S p (mesh ε) A w)
include obs

theorem point (h : Lift B₀ ε K A w) (up : 0 < mesh ε) (small : mesh ε ≤ δ)
    (U : Uniform p A δ J) (ω : Config) (mem : ω ∈ B₀.cell) :
    |(S.final ω).prob - (Phi S.start.offsets +
      a S.start.offsets * (w ω + k S.start.offsets * innovation B₀ w ω))| ≤
      (J+A)*mesh ε^3 := by
  have j := h.jump ω mem
  have t := U.expansion _ _ _ _ _ up small obs.close (h.tip ω mem)
    ⟨j.elapsed,j.tick⟩ (obs.move ω mem)
  apply (abs_sub_le _ (Phi (S.final ω).offsets) _).trans
  unfold innovation
  rw [← sub_sub (Phi (S.final ω).offsets)]
  linarith only [obs.last ω mem,t]

theorem integrated (h : Lift B₀ ε K A w) (test : B₀.Testable)
    (up : 0 < mesh ε) (small : mesh ε ≤ δ) (U : Uniform p A δ J) :
    |a S.start.offsets| * |B₀.total w + k S.start.offsets * defect B₀ w| ≤
      (J+2*A)*mesh ε^3*B₀.mass := by
  let z := S.start.offsets
  have i := h.innovation_int test
  have fi : IntegrableOn (fun ω => Phi z + a z * (w ω + k z * innovation B₀ w ω))
      B₀.cell (siteLaw critical) :=
    (integrable_const _).add ((h.integrable.add (i.const_mul _)).const_mul _)
  have f := Block.scaled_diff (B := B₀) zero_le_one (S.integrable Quad.prob) fi
    (C := (J+A)*mesh ε^3) (fun ω mem => by rw [mul_one];exact obs.point h up small U ω mem)
  rw [mul_one,S.martingale test.1,h.linear_total test z] at f
  have g : |B₀.mass*S.start.prob-B₀.mass*Phi z| ≤ A*mesh ε^3*B₀.mass := by
    rw [← mul_sub,abs_mul,abs_of_nonneg B₀.mass_nonneg,mul_comm B₀.mass]
    exact mul_le_mul_of_nonneg_right obs.start B₀.mass_nonneg
  let u := a z * (B₀.total w + k z * defect B₀ w)
  rw [← abs_mul]
  change |u| ≤ _
  rw [abs_le]
  change |B₀.mass*S.start.prob-(B₀.mass*Phi z + u)| ≤ _ at f
  obtain ⟨l,r⟩ := abs_le.mp f
  obtain ⟨x,y⟩ := abs_le.mp g
  constructor <;> linarith only [l,r,x,y]

theorem row (h : Lift B₀ ε K A w) (test : B₀.Testable) (hp : p ∈ chart)
    (up : 0 < mesh ε) (small : mesh ε ≤ δ) (U : Uniform p A δ J) :
    |k S.start.offsets - k p| ≤ separation ∧
    |B₀.total w + k S.start.offsets * defect B₀ w| ≤ rowBound p A J * (mesh ε^3*B₀.mass) := by
  obtain ⟨le,low⟩ := U.close _ _ up small obs.close
  have pos := abs_pos.mpr (a_neg hp).ne
  refine ⟨le,?_⟩
  rw [rowBound,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  apply (mul_le_mul_of_nonneg_right low (abs_nonneg _)).trans
  rw [← mul_assoc]
  exact obs.integrated h test up small U

end Observed

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
