import KiwiLean.R007.WhiteShiftSupport
import KiwiLean.R007.StationaryRawEndMark
import KiwiLean.R007.WhiteSheetProduct
/-! Readouts from a fresh auxiliary white sheet at the microscopic and
macroscopic end have an EXACT fixed product law when the caps are
disjoint. This is used for the genuine sum sheet and fresh reserve,
not for the reference white sheet after retention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace

theorem auxiliary_two_caps_product {Ω κ ι:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {R T:ℝ}(sep:2*R≤T)(u:κ→Driving)(v:ι→Driving)
    (hu:∀i,sheetSupported (Ioc 0 R) (u i))(hv:∀i,sheetSupported (Ioc 0 R) (v i)):
    MeasurePreserving (fun w=>(rawCapRead J 0 u w,rawCapRead J (T-R) v w)) P
      ((P.map (sheetRead J u)).prod (P.map (sheetRead J v))):=by
  let l:=rawCapRead J 0 u
  let r:=rawCapRead J (T-R) v
  have lm:Measurable l:=Measurable.of_eval (fun _=>eval_meas J _)
  have rm:Measurable r:=Measurable.of_eval (fun _=>eval_meas J _)
  have H:IndepFun l r P:=eval_indep law (fun i=>whiteShift 0 (u i))
    (fun j=>whiteShift (T-R) (v j)) (fun i j=>disjoint_sheet_inner
      (white_shift_supported (hu i) 0) (white_shift_supported (hv j) (T-R))
      (Ioc_disjoint_Ioc_of_le (by linarith)))
  have L:P.map l=P.map (sheetRead J u):=(translated_raw_law law u 0).map_eq
  have V:P.map r=P.map (sheetRead J v):=(translated_raw_law law v (T-R)).map_eq
  refine ⟨lm.prodMk rm,?_⟩
  exact (H.map_prod_eq_prod_map_map lm.aemeasurable rm.aemeasurable).trans (by rw [L,V])

theorem unchanged_auxiliary_after_reference {Ω κ ι Z:Type}[MeasurableSpace Ω][MeasurableSpace Z]
    {P:Measure Ω}[IsProbabilityMeasure P]{J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {R T:ℝ}(sep:2*R≤T)(u:κ→Driving)(v:ι→Driving)
    (hu:∀i,sheetSupported (Ioc 0 R) (u i))(hv:∀i,sheetSupported (Ioc 0 R) (v i))
    (μ:Measure Z)[IsFiniteMeasure μ]:
    MeasurePreserving (fun z:Z×Ω=>(z.1,(rawCapRead J 0 u z.2,rawCapRead J (T-R) v z.2))) (μ.prod P)
      (μ.prod ((P.map (sheetRead J u)).prod (P.map (sheetRead J v)))):=
  (MeasurePreserving.id μ).prod (auxiliary_two_caps_product law sep u v hu hv)
#print axioms auxiliary_two_caps_product
#print axioms unchanged_auxiliary_after_reference
end KiwiLean.R007.Gaussian
