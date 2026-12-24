import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic
/-! Identifiability from convergent first-moment probes, without assuming
that either a shape ratio or an individual unknown amplitude converges. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.PivotalCalibration

private theorem fixed_approximation {f : ℝ → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ z : ℝ, ∀ᶠ R in atTop, |f R-z| < ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchy_map_iff_exists_tendsto.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hp
  obtain ⟨z,hz⟩ := h (ε/2) (half_pos hp)
  refine ⟨{x : ℝ | |x-z| < ε/2},hz,?_⟩
  intro x hx y hy
  rw [Real.dist_eq]
  have xx := abs_lt.mp (show |x-z| < ε/2 from hx)
  have yy := abs_lt.mp (show |y-z| < ε/2 from hy)
  exact abs_lt.mpr ⟨by linarith only [xx.1,yy.2],by linarith only [xx.2,yy.1]⟩

/-- Only probes at fixed positive scale have a limit. Their limiting
values can vary arbitrarily with the scale. -/
theorem of_convergent_probes {g:ℝ→ℝ} {d l U:ℝ} (dp:0<d) (lp:0<l)
    (bounds:∀ᶠ R in atTop,g R∈Icc l U)
    (probes:∀ε:ℝ,0<ε → ∃m:ℝ→ℝ,∃a:ℝ,Tendsto m atTop (𝓝 a) ∧
      ∀ᶠ R in atTop,|g R*m R-d|<ε) :
    ∃c∈Icc l U, Tendsto g atTop (𝓝 c) := by
  let f (R:ℝ):=d/g R
  have lower:0<U := by obtain ⟨R,hR⟩:=bounds.exists;exact lp.trans_le (hR.1.trans hR.2)
  have approx:∀ε:ℝ,0<ε → ∃a:ℝ,∀ᶠ R in atTop,|f R-a|<ε := by
    intro ε ep
    obtain ⟨m,a,lim,close⟩:=probes (ε*l/2) (by positivity)
    refine ⟨a,?_⟩
    filter_upwards [bounds, close, Metric.tendsto_nhds.mp lim (ε/2) (half_pos ep)] with R b c n
    rw [Real.dist_eq] at n
    have gp:=lp.trans_le b.1
    have half:|f R-m R|<ε/2 := by
      have eq:f R-m R=(d-g R*m R)/g R := by dsimp only [f];field_simp
      rw [eq,abs_div,abs_of_pos gp,abs_sub_comm,div_lt_iff₀ gp]
      calc _ < ε*l/2 := c
           _ = (ε/2)*l := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left b.1 (half_pos ep).le
    exact (abs_sub_le (f R) (m R) a).trans_lt ((add_lt_add half n).trans_eq (add_halves ε))
  obtain ⟨L,lim⟩:=fixed_approximation approx
  have Llo:d/U ≤ L := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
    filter_upwards [bounds] with R b
    exact div_le_div_of_nonneg_left dp.le (lp.trans_le b.1) b.2
  have Lp:0<L:=(div_pos dp lower).trans_le Llo
  have fin:Tendsto g atTop (𝓝 (d/L)) := by
    refine (tendsto_const_nhds.div lim Lp.ne').congr' ?_
    filter_upwards [bounds] with R b
    have gp:=lp.trans_le b.1
    change d/(d/g R)=g R
    field_simp [dp.ne',gp.ne']
  exact ⟨d/L,⟨le_of_tendsto_of_tendsto tendsto_const_nhds fin (bounds.mono (fun _ h=>h.1)),
    le_of_tendsto_of_tendsto fin tendsto_const_nhds (bounds.mono (fun _ h=>h.2))⟩,fin⟩

#print axioms of_convergent_probes
end KiwiLean.R404.PivotalCalibration