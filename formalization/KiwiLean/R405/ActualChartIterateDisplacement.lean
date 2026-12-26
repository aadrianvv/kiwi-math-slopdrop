import KiwiLean.R405.CompactLocalIterates
import KiwiLean.R405.ConePowerDisplacement
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic

namespace KiwiLean.R405
open Set Filter Function MeasureTheory
open scoped Topology
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X:Set E}

/-- The actual local chart is a map to the compact chordal realization. Its
near-origin image is a neighborhood, rather than a merely continuous
parametrized subset. For all iterates its real radial path has the same
integrable power-speed bound, independent of the iterate. -/
structure IteratedConeChart (f:X→X) (a:X) where
  chart : ℂ→X
  atZero : chart 0=a
  near : Filter.map chart (𝓝 (0:ℂ))=𝓝 a
  p : ℝ
  integrablePower : -1<p
  rad : ℝ
  rad_pos : 0<rad
  C : ℝ
  C_nonneg : 0≤C
  continuousPath : ∀ (n:ℕ)(w:ℂ),‖w‖<rad→
    ContinuousOn (fun t:ℝ=> (((f^[n]) (chart (t • w))):E)) (Icc 0 1)
  differentiablePath : ∀ (n:ℕ)(w:ℂ),‖w‖<rad→
    DifferentiableOn ℝ (fun t:ℝ=> (((f^[n]) (chart (t • w))):E)) (Ioo 0 1)
  speed : ∀ (n:ℕ)(w:ℂ),w≠0→‖w‖<rad→∀ᵐ t ∂volume,
    t∈Ioo (0:ℝ) 1→‖deriv (fun s:ℝ=> (((f^[n]) (chart (s • w))):E)) t‖≤
      (C*‖w‖^(p+1)) * |t|^p

/-- The exact derivative bound controls the actual original chordal
displacement. In particular no construction of a possibly singular
geodesic metric is needed. -/
theorem IteratedConeChart.displacement {f:X→X} {a:X} (C:IteratedConeChart f a)
    (n:ℕ) {w:ℂ} (wn:w≠0) (wr:‖w‖<C.rad) :
    dist ((f^[n]) a) ((f^[n]) (C.chart w))≤
      C.C*‖w‖^(C.p+1)/(C.p+1) := by
  have H := cone_power_displacement (C.continuousPath n w wr) (C.differentiablePath n w wr)
    C.integrablePower (C.speed n w wn wr)
  change ‖(((f^[n]) (C.chart ((1:ℝ) • w))):E)-(((f^[n]) (C.chart ((0:ℝ) • w))):E)‖≤_ at H
  rw [one_smul,zero_smul,C.atZero] at H
  rw [dist_comm,Subtype.dist_eq,dist_eq_norm]
  exact H

theorem IteratedConeChart.local_modulus {f:X→X} {a:X} (C:IteratedConeChart f a) :
    ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀ n:ℕ,∀ b:X,
      dist a b<δ→dist ((f^[n]) a) ((f^[n]) b)<ε := by
  intro ε ep
  have hpow : ContinuousAt (fun w:ℂ=> C.C*‖w‖^(C.p+1)/(C.p+1)) 0 := by
    exact continuousAt_const.mul ((continuous_norm.continuousAt).rpow_const (Or.inr (by linarith [C.integrablePower]))) |>.div_const _
  have Z : C.C*‖(0:ℂ)‖^(C.p+1)/(C.p+1)=0 := by
    simp [Real.zero_rpow (by linarith [C.integrablePower] : C.p+1≠0)]
  have H : ∀ᶠ w:ℂ in 𝓝 0, C.C*‖w‖^(C.p+1)/(C.p+1)<ε := by
    have H := hpow.tendsto
    rw [Z] at H
    exact H.eventually (Iio_mem_nhds ep)
  have Hr : ∀ᶠ w:ℂ in 𝓝 0, ‖w‖<C.rad := by
    filter_upwards [Metric.ball_mem_nhds (0:ℂ) C.rad_pos] with w hw
    simpa [Metric.mem_ball,dist_eq_norm] using hw
  let W : Set ℂ := {w | ‖w‖<C.rad ∧ C.C*‖w‖^(C.p+1)/(C.p+1)<ε}
  have hw : W ∈ 𝓝 0 := Hr.and H
  have hc : C.chart '' W ∈ 𝓝 a := by
    rw [←C.near]
    exact Filter.image_mem_map hw
  obtain ⟨δ,dp,bd⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨δ,dp,fun n b hb=>?_⟩
  have hba : b∈C.chart '' W := bd (by simpa [Metric.mem_ball,dist_comm] using hb)
  obtain ⟨w,hw,eq⟩ := hba
  by_cases hn:w=0
  · subst w
    rw [C.atZero] at eq
    subst b
    simpa using ep
  · rw [←eq]
    exact (C.displacement n hn hw.1).trans_lt hw.2

/-- Final compactness exclusion for a flat rational map once its genuine
local radial speed bounds are supplied. -/
theorem injective_of_iterated_cone_charts [CompactSpace X] {f:X→X} (hs:Surjective f)
    (charts:∀ a:X,IteratedConeChart f a) : Injective f :=
  injective_of_local_iterate_displacement hs (fun a=>(charts a).local_modulus)

#print axioms IteratedConeChart.displacement
#print axioms IteratedConeChart.local_modulus
#print axioms injective_of_iterated_cone_charts
end
end KiwiLean.R405
