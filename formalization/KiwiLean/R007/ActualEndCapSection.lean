import KiwiLean.R007.ActualEndCapSectionCore
import KiwiLean.R007.AccumulatedEndCapPrice
/-! A true pointwise two-end section bound for arbitrary jointly observed
raw cap packets. No constraint at all is made on the record in the caps.
Only the two Gaussian coordinates exported into the center affect the bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem actual_endcap_section {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (n:ℕ):∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀ {T:ℝ},1≤T→∀{ι κ:Type} [Countable ι]
    (t k:ι→ℝ) (u:κ→Driving), (∀ i,t i∈Icc 0 T)→(∀ i,0≤k i)→(∀i,sheetSupported (capSupport T n) (u i))→
    let tm:=fun i:CenterIndex t T n=>t i.val
    let km:=fun i:CenterIndex t T n=>k i.val
    let R:=sheetRead J (fun i=>packetLoad n (T-n) (tm i))
    ∀ x:((κ⊕Bool)→ℝ),(P.map R).real (Prod.mk x ⁻¹' capTest T n tm km) ≤
      B*(1+exp (n/2:ℝ)*capRadius x)^α*P.real {w|∀i,J (interior T (t i)) w≤k i} :=
  endcap_section_of_price law n (outside_endcap_price (J:=J) law n (by norm_num : (0:ℝ)<1/2))
end KiwiLean.R007.Gaussian
