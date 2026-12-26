import KiwiLean.S0003.PoincareChartUpperRead
import KiwiLean.S0003.PoincareLocalChart
/-! Genuine physical chart Poincaré at a concrete anchor: the ordinary
Haar mean of its smooth pullback. Both volume distortions and the
derivative distortion are displayed; no local variance bound is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ENNReal NNReal
variable {H X:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace X]

theorem actual_chart_poincare_transfer (μ:Measure H) [μ.IsAddHaarMeasure] (ξ:Measure X)
    (a:H) {R:ℝ} (rp:0<R) (U:Set X) (φ:H→X) (φm:Measurable φ)
    (J:H→ℝ≥0∞) (j w:ℝ≥0) (jp:0<j)
    (low:∀x∈closedBall a R,(j:ℝ≥0∞)≤J x) (high:∀x∈closedBall a R,J x≤(w:ℝ≥0∞))
    (change:((μ.restrict (closedBall a R)).withDensity J).map φ=ξ.restrict U)
    (f:X→ℝ) (fm:Measurable f) (F:H→ℝ) (D:H→H→L[ℝ]ℝ) (hd:∀x,HasFDerivAt F (D x) x)
    (dc:Continuous D) (same:∀x∈closedBall a R,f (φ x)=F x) (g:X→ℝ)
    (gi:IntegrableOn g U ξ) (g0:∀x,0≤g x) {Q:ℝ} (q0:0≤Q)
    (eng:∀x∈closedBall a R,‖D x‖^2≤Q*g (φ x)):
    let m:=(∫x in closedBall a R,F x ∂μ)/μ.real (closedBall a R)
    (∫x in U,(f x-m)^2 ∂ξ)≤
      ((w:ℝ)*(4*(R^2*2^Module.finrank ℝ H))*(Q/(j:ℝ)))*(∫x in U,g x ∂ξ) :=by
  intro m
  let C:=closedBall a R
  let ρm:=μ.restrict C
  have cmp:IsCompact C:=isCompact_closedBall _ _
  have mem:∀ᵐx ∂ρm,x∈C:=ae_restrict_mem measurableSet_closedBall
  have h0:Continuous F:=continuous_iff_continuousAt.mpr (fun x=>(hd x).continuousAt)
  have f2:Continuous (fun x:H=>(F x-m)^2):=(h0.sub continuous_const).pow 2
  have i2:Integrable (fun x:H=>(F x-m)^2) ρm:=f2.continuousOn.integrableOn_compact cmp
  let z:=fun p:X=>(f p-m)^2
  have ident:(fun x:H=>z (φ x))=ᵐ[ρm]fun x=>(F x-m)^2:=mem.mono (fun x hx=>by dsimp only [z];rw [same x hx])
  have pull:Integrable (z ∘ φ) ρm:=i2.congr ident.symm
  have left:=chart_upper_mass ρm (ξ.restrict U) φ φm J w (mem.mono high) change.ge z
    ((fm.sub measurable_const).pow_const _) pull (fun _=>sq_nonneg _)
  rw [integral_congr_ae ident] at left
  have ee:=chart_density_read ρm (ξ.restrict U) φ φm J j jp (mem.mono low) change.le
    (fun x:H=>‖D x‖^2) ((dc.norm.pow 2).continuousOn.integrableOn_compact cmp) g gi g0 q0 (mem.mono eng)
  have p:=actual_ball_poincare μ a rp F D hd dc
  let A:=4*(R^2*2^(Module.finrank ℝ H):ℝ)
  have an:0≤A:=by unfold A;positivity
  have bound:=p.trans (mul_le_mul_of_nonneg_left ee an)
  exact left.trans ((mul_le_mul_of_nonneg_left bound w.coe_nonneg).trans_eq (by ring))

#print axioms actual_chart_poincare_transfer
end KiwiLean.S0003
