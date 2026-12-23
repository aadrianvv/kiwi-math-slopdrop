import KiwiLean.R404.Dec23UnqualifiedAreaReads
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! An actual bounded continuous test function on an ordinary finite
connectivity diagram and two lists of OLD critical cell masses. Thus weak
convergence of this joint diagram implies convergence of the signed volume
readout, without assuming the limiting distribution has no mass atoms. -/
noncomputable section
namespace KiwiLean.R404.TerminalArea
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology BoundedContinuousFunction Classical
variable {β:Type*} [Fintype β]

abbrev TerminalDiagram (β:Type*) := (Finset β→Bool) × (β→ℝ) × (β→ℝ)

def diagramProbe (φ:ℝ→ℝ)(keep:Finset β→Bool)(d:TerminalDiagram β):ℝ:=
  measuredProbe (fun S=>d.1 S=true) d.2.1 d.2.2 φ keep

theorem continuous_diagramProbe {φ:ℝ→ℝ}(hc:Continuous φ)(keep:Finset β→Bool):
    Continuous (diagramProbe φ keep):=by
  apply continuous_iff_continuousAt.mpr
  intro d
  apply measuredProbe_tendsto hc keep
  · intro S
    have H:Tendsto (fun u:TerminalDiagram β=>u.1 S) (𝓝 d) (𝓝 (d.1 S)):=
      ((continuous_apply S).comp continuous_fst).continuousAt
    rw [nhds_discrete Bool,tendsto_pure] at H
    exact H.mono fun i eq=>by rw [eq]
  · intro j
    exact ((continuous_apply j).comp (continuous_fst.comp continuous_snd)).continuousAt
  · intro j
    exact ((continuous_apply j).comp (continuous_snd.comp continuous_snd)).continuousAt

def cappedDiagram {φ:ℝ→ℝ}(hc:Continuous φ)(keep:Finset β→Bool){M:ℝ}(mp:0≤M):
    BoundedContinuousFunction (TerminalDiagram β) ℝ:=
  BoundedContinuousFunction.mkOfBound ⟨fun d=>min M (max 0 (diagramProbe φ keep d)),
    continuous_const.min (continuous_const.max (continuous_diagramProbe hc keep))⟩ M fun x y=>by
    change dist (min M (max 0 (diagramProbe φ keep x))) (min M (max 0 (diagramProbe φ keep y)))≤M
    rw [Real.dist_eq]
    have bounds d:0≤min M (max 0 (diagramProbe φ keep d)) ∧ min M (max 0 (diagramProbe φ keep d))≤M:=
      ⟨le_min mp (le_max_left _ _),min_le_left _ _⟩
    exact abs_le.mpr ⟨by linarith only [(bounds x).1,(bounds y).2],by linarith only [(bounds x).2,(bounds y).1]⟩

theorem capped_diagram_means {J:Type*}{l:Filter J}{μ:J→ProbabilityMeasure (TerminalDiagram β)}{ν:ProbabilityMeasure (TerminalDiagram β)}
    (weak:Tendsto μ l (𝓝 ν)){φ:ℝ→ℝ}(hc:Continuous φ)(keep:Finset β→Bool){M:ℝ}(mp:0≤M):
    Tendsto (fun j=>∫d,min M (max 0 (diagramProbe φ keep d)) ∂(μ j:Measure (TerminalDiagram β))) l
      (𝓝 (∫d,min M (max 0 (diagramProbe φ keep d)) ∂(ν:Measure (TerminalDiagram β)))):=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp weak (cappedDiagram hc keep mp)

#print axioms continuous_diagramProbe
#print axioms capped_diagram_means
end KiwiLean.R404.TerminalArea
end
