import KiwiLean.R007.PhysicalIntegerPrice
import KiwiLean.R007.WholeSeamBill
/-! Bind both continuous and integer prices directly to the single *log
white sheet* driven by the original partition sampler. The swap from x to
log x preserves all joint observations under the same retained wall.
No independent redraw of the reference is permitted. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox
open scoped ENNReal NNReal Topology

theorem logarithmic_thermal_grid_price {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {g r:ℝ}(ag:1/sqrt 2≤g)(gr:g<r)(r1:r≤1)(p:ℕ)(pp:0<p):
    ∃C:ℝ,0≤C ∧ ∀{m:ℕ}(hm:0<m)(_T₁:1≤log ((m:ℝ)+1))(σ:ℕ→ℝ)
      (_amp:∀(b:PacketIndex m) i,i∈range (packetCount b)→
        abs (σ (packetStart b+i)-1)≤4*(packetStart b:ℝ)/m+4/sqrt (packetStart b:ℝ))
      {ι:Type}[Countable ι](t h:ι→ℝ)(_times:∀i,t i∈Icc 0 (log ((m:ℝ)+1)))(_levels:∀i,0≤h i)
      {w:ℝ},0<w→
    let T:=log ((m:ℝ)+1)
    let X:=fun (z:Ω)(j:ℕ⊕ℝ)=>J (Sum.elim KiwiLean.R007.Switch.Low.logCell (interior T) j) z
    let A:={z|∀i,J (interior T (t i)) z≤h i}
    (P.restrict A).real (X ⁻¹' thermalCutBad m r w σ)≤P.real A*C/w^p:=by
  obtain ⟨C,c0,S⟩:=physical_integer_grid_price law ag gr r1 p pp
  refine ⟨C,c0,?_⟩
  intro m hm time σ amp ι _ t h times levels w wp T X A
  have E:=retained_joint_physical_log law law T t h _ (measurable_thermalCutBad m r w σ)
  obtain ⟨R,H⟩:=E
  rw [←H,←R];exact S hm time σ amp t h times levels wp
#print axioms logarithmic_thermal_grid_price
end KiwiLean.R007.Gaussian
