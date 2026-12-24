import KiwiLean.R404.Dec24SkorokhodDistance
import KiwiLean.R404.ShortcutWeakVaryingClock
/-! Global GPS (9.8) dominates its positive summands. At arbitrary
moving times, a *single* symmetric integer interval strictly containing
the two limiting times already suffices. This proves weak joint
evaluation from the genuine printed distance, without inserting a
separate alignment or a pathwise Skorokhod representation as a premise. -/
noncomputable section
namespace KiwiLean.R404.GPSClockDistance
open Set Filter MeasureTheory Topology
open scoped ENNReal
variable {Z T:Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [PseudoMetricSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
def whole (x y:ℝ→Z):ℝ≥0∞ :=
  ∑' k:ℕ, ENNReal.ofReal ((2⁻¹:ℝ)^(k+1)) * interval ((k:ℝ)+1) x y

omit [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace T] [OpensMeasurableSpace T] in
theorem read_whole {ev:T→ℝ→Z} (metric:∀ a b,whole (ev a) (ev b)≤ENNReal.ofReal (dist a b))
    {x:ℕ→T}{y:T}{u:ℕ→ℝ}{t:ℝ}(seq:Tendsto x atTop (𝓝 y))(clock:Tendsto u atTop (𝓝 t))
    (noJump:ContinuousAt (ev y) t) : Tendsto (fun n=>ev (x n) (u n)) atTop (𝓝 (ev y t)) := by
  obtain ⟨k,hk⟩:=exists_nat_gt |t|
  have inside:t∈Ioo (-((k:ℝ)+1)) ((k:ℝ)+1):=
    ⟨by linarith only [hk,neg_abs_le t],by linarith only [hk,le_abs_self t]⟩
  apply read_interior inside _ clock noJump
  intro h hp
  let c:ℝ:=(2⁻¹:ℝ)^(k+1)
  have cp:0<c:=by dsimp [c];positivity
  filter_upwards [Metric.tendsto_nhds.mp seq (c*h) (mul_pos cp hp)] with n near
  by_contra! contra
  have point : ENNReal.ofReal c*interval ((k:ℝ)+1) (ev (x n)) (ev y) ≤ whole (ev (x n)) (ev y) :=
    ENNReal.le_tsum (f:=fun i:ℕ=>ENNReal.ofReal ((2⁻¹:ℝ)^(i+1))*interval ((i:ℝ)+1) (ev (x n)) (ev y)) k
  have ne:ENNReal.ofReal (dist (x n) y)<ENNReal.ofReal (c*h):=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mpr near
  rw [ENNReal.ofReal_mul cp.le] at ne
  exact ((ne.trans_le (mul_le_mul_right contra _)).trans_le (point.trans (metric _ _))).false

theorem joint_weak_from_whole [SecondCountableTopology Z] {μ:ℕ→ProbabilityMeasure T} {ν:ProbabilityMeasure T}
    (weak:Tendsto μ atTop (𝓝 ν)) (ev:T→ℝ→Z) (B:∀t,Measurable (fun x=>ev x t))
    (metric:∀ a b,whole (ev a) (ev b)≤ENNReal.ofReal (dist a b))
    (noJump:∀ t:ℝ,∀ᵐx ∂(ν:Measure T),ContinuousAt (ev x) t)
    {s u:ℕ→ℝ}{a b:ℝ}(sa:Tendsto s atTop (𝓝 a))(ub:Tendsto u atTop (𝓝 b)) :
    Tendsto (fun n=>(μ n).map (fun x=>(ev x (s n),ev x (u n)))) atTop (𝓝 (ν.map (fun x=>(ev x a,ev x b)))) := by
  let bad:Set T:={x|¬(ContinuousAt (ev x) a ∧ ContinuousAt (ev x) b)}
  have null:(ν:Measure T) bad=0:=ae_iff.mp ((noJump a).and (noJump b))
  apply tendsto_probabilityMeasure_of_varying_map weak
    (fun n x=>(ev x (s n),ev x (u n))) (fun x=>(ev x a,ev x b))
    (fun n=>⟨(B (s n)).prodMk (B (u n)),rfl⟩) ⟨(B a).prodMk (B b),rfl⟩ bad null
  intro l x y incr conv ok
  have cont:ContinuousAt (ev y) a ∧ ContinuousAt (ev y) b:=not_not.mp ok
  exact (read_whole metric conv (sa.comp incr) cont.1).prodMk_nhds
    (read_whole metric conv (ub.comp incr) cont.2)
#print axioms read_whole
#print axioms joint_weak_from_whole
end KiwiLean.R404.GPSClockDistance
