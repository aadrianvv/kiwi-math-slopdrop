import KiwiLean.R007.MarkedSoftCapError
import KiwiLean.R007.RawMarkedCapProxy
import KiwiLean.R007.WhiteShiftSupport
import KiwiLean.R007.SoftMarkedPairCore
/-! Unnormalized error for passing from an actual two-ended soft survival
test to the fixed-pin, finite-cap observation. Crucially this is uniform in
both arbitrary raw Borel endpoint tests, and costs only unmarked survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal

def rawMarkedSoft {Ω α β:Type} [MeasurableSpace Ω] {P:Measure Ω}
    (J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P) (T R D η:ℝ) (u:α→Gaussian.Driving) (v:β→Gaussian.Driving)
    (A:Set (α→ℝ)) (B:Set (β→ℝ)):Set Ω:=
    rawEndpointMark J T R u v A B ∩{w|∀q:ℚ,J (interior T (grid T q)) w≤softProfile T D η (grid T q)}

theorem raw_marked_cap_estimate {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:Gaussian.Driving →ₗᵢ[ℝ] Lp ℝ 2 P} (law:∀ y,HasLaw ⇑(J y) (gaussianReal 0 (‖y‖₊^2)) P)
    {η:ℝ} (hη:0<η):
    ∃ c d:ℝ,0≤c ∧ 0≤d ∧ ∀{D S e R:ℝ},0≤D→0≤S→0<e→e≤1/2→∀ n:ℕ,R≤n→1≤(n:ℝ)+S+n→
    ∀{α β:Type} (u:α→Gaussian.Driving) (v:β→Gaussian.Driving), (∀i,sheetSupported (Ioc 0 R) (u i))→
    (∀j,sheetSupported (Ioc 0 R) (v j))→∀(A:Set (α→ℝ)) (B:Set (β→ℝ)),MeasurableSet A→MeasurableSet B→
    let T:ℝ:=n+S+n;let H:=P.real (rawPinCap J R n S D η e u v A B)/independentPinMass 0 e
    let Z:=P.real (rawMarkedSoft J T R D η u v A B)
    0≤Z-H ∧ Z-H≤(exp (c*D*exp (-η)^n/(1-exp (-η)))-1+d*e)*cappedMass P J n S D η:=by
  obtain ⟨c,d,hc,hd,bound⟩:=marked_soft_to_capped_pin law hη
  refine ⟨c,d,hc,hd,?_⟩
  intro D S e R d0 s0 e0 e1 n rn hh α β u v su sv A B ma mb T H Z
  let w:α⊕β→Gaussian.Driving:=Sum.elim (fun i=>whiteShift 0 (u i)) (fun j=>whiteShift (T-R) (v j))
  have rt:R≤T:=by dsimp [T];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have support:∀j,sheetSupported (Ioc 0 T) (w j):=white_shifted_two_ends_supported rt u v su sv
  have E:(fun (z:Ω) i=>J (w i) z) ⁻¹' joinMark A B=rawEndpointMark J T R u v A B:=rfl
  have G:=bound d0 s0 e0 e1 n hh w support (joinMark A B) (joinMark_meas ma mb)
  dsimp only at G
  rw [E] at G
  simpa only [Z,H,rawMarkedSoft,rawPinCap,whiteCapProxy,T,inter_assoc] using G
#print axioms raw_marked_cap_estimate
end KiwiLean.R007.Gaussian
