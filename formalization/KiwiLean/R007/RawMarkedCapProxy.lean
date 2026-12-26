import KiwiLean.R007.StationaryRawEndMark
import KiwiLean.R007.WhiteSoftCapLaw
/-! Raw observations on the first and last R units of white noise, both taken
from the actual pinned stationary coupling. Optional tests use the same coordinates
for all four endpoint combinations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal

def optionalRaw {X:Type*} (i:Bool) (A:Set X):Set X:=if i then A else univ

theorem optional_raw_meas {X:Type*} [MeasurableSpace X] {A:Set X} (ma:MeasurableSet A) (i:Bool):
    MeasurableSet (optionalRaw i A):=by cases i <;> simp [optionalRaw,ma]

def rawEndpointMark {Ω α β:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (T R:ℝ) (u:α→Gaussian.Driving) (v:β→Gaussian.Driving)
    (A:Set (α→ℝ)) (B:Set (β→ℝ)):Set Ω:=
    rawCapRead J 0 u ⁻¹' A∩rawCapRead J (T-R) v ⁻¹' B

def rawPinCap {Ω α β:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (R L S D η e:ℝ) (u:α→Gaussian.Driving) (v:β→Gaussian.Driving)
    (A:Set (α→ℝ)) (B:Set (β→ℝ)):Set Ω:=
    rawEndpointMark J (L+S+L) R u v A B ∩whiteCapProxy J L D η e S

theorem raw_record_optional {Ω X Y:Type} [MeasurableSpace Ω] {P:Measure Ω}
    {f:Ω→X} {g:Ω→Y} {A:Set X} {E:Set Y} (h:∀ᵐw ∂P,f w∈A ↔ g w∈E) (i:Bool):
    ∀ᵐw ∂P,f w∈optionalRaw i A ↔ g w∈optionalRaw i E:=by
  cases i
  · simp [optionalRaw]
  · simpa only [optionalRaw, ↓reduceIte] using h
#print axioms raw_record_optional
end KiwiLean.R007.Gaussian
