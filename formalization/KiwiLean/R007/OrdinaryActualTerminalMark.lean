import KiwiLean.R007.OrdinaryRetainedTerminalPrice
import KiwiLean.R007.OrdinaryToleranceCensus
/-! An upper tail for the *actual* final two-wing Gibbs area contrast
on retained countable walls. A large contrast forces either a true
integer-coupling exception at m+1 or a negative endpoint excursion
of the very same Gaussian reference. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open KiwiLean.P4a (grid grid_mem)
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier KiwiLean.R007.Switch.Low
open KiwiLean.R007.Switch KiwiLean.R007.BlockFourier.Temperature
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

def lastWingContrast (m:ℕ)(M:ℝ)(v:ArrayPair m):ℝ:=
  rdgap m v/(2*M)/sqrt ((m:ℝ)+1)

theorem last_wing_excursion {Ω:Type*}{m:ℕ}{M w x η:ℝ}(F:Ω→ArrayPair m)(W:ℝ→Ω→ℝ):
    {z|x+w<lastWingContrast m M (F z)}⊆
      integerCouplingBad m η w (actualUnscaledSign M F) (fun y z=>W (log y) z) ∪
      {z|W (log ((m:ℝ)+1)) z≤-x}:=by
  intro z hz
  classical
  by_cases h:W (log ((m:ℝ)+1)) z≤-x
  · exact Or.inr h
  left
  refine ⟨m+1,by omega,le_rfl,?_⟩
  have sp:0<sqrt ((m:ℝ)+1):=sqrt_pos.mpr (by positivity)
  have ht:0≤log ((m:ℝ)+1):=log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have wh:=lt_of_not_ge h
  have hr: (x+w)*sqrt ((m:ℝ)+1)<rdgap m (F z)/(2*M):=(lt_div_iff₀ sp).mp hz
  have fl:=mul_lt_mul_of_pos_left wh sp
  simp only [Nat.cast_add,Nat.cast_one,actualUnscaledSign,last_true_gap,endDepth,sub_self,
    min_eq_right ht,mul_zero,exp_zero,mul_one,neg_div,sub_neg_eq_add]
  apply lt_of_lt_of_le _ (le_abs_self _)
  nlinarith only [hr,fl]

theorem genuine_retained_terminal_contrast {Ω:Type}[MeasurableSpace Ω]{P:Measure Ω}[IsProbabilityMeasure P]
    {J:Driving→ₗᵢ[ℝ]Lp ℝ 2 P}(law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {r:ℝ}(ep:0< -log r)(eh:-log r≤1/4):
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{Y:Type}[MeasurableSpace Y](V:Measure Y)[IsProbabilityMeasure V]
      {m:ℕ}{M Cg:ℝ}{p:ℕ}(F:(Ω×Ω)×Y→ArrayPair m),
    let T:=log ((m:ℝ)+1)
    let W:=fun t z=>J (interior T t) z
    let Z:=P.real {z|∀i:ℚ,W (grid T i) z≤0}
    terminalHeldGrid P V m M r Cg p F W→1≤T→∀{D w:ℝ},0≤D→0<w→∀x:ℝ,
    let A:={z:Ω|∀i:ℚ,W (grid T i) z≤D*exp (log r*endDepth T (grid T i))}
    let Q:=((P.restrict A).prod P).prod V
    Q.real {z|x+physicalBillAmplitude r w<lastWingContrast m M (F z)}
      ≤P.real A*Cg/w^p+exp (1/2-x)*(B*(1+(D+2))^α*Z):=by
  obtain ⟨B,α,bp,ap,G⟩:=retained_negative_terminal_price law ep eh
  refine ⟨B,α,bp,ap,?_⟩
  intro Y _ V _ m M Cg p F T W Z hold time D w D0 wp x A Q
  let L: Set Ω:={z|W T z≤-x}
  have me:MeasurableSet L:=measurableSet_le (eval_meas J _) measurable_const
  have g:=G time (grid T) (grid_mem (zero_le_one.trans time)) D0 x
  simp only [neg_neg] at g
  let pr:(Ω×Ω)×Y→Ω:=fun z=>z.1.1
  have ll:MeasurePreserving pr Q (P.restrict A):=measurePreserving_fst.comp measurePreserving_fst
  have A0:Q.real (pr ⁻¹' L)=P.real (A∩L):=by
    rw [global_packet_event ll L me,measureReal_restrict_apply me,inter_comm]
  have contained:=last_wing_excursion (m:=m) (M:=M) (η:=-log r) (w:=physicalBillAmplitude r w)
    (x:=x) F (fun t z=>W t z.1.1)
  exact ((measureReal_mono contained (measure_ne_top Q _)).trans (measureReal_union_le ..)).trans
    (add_le_add (hold D D0 time w wp) (A0.le.trans g))

#print axioms genuine_retained_terminal_contrast
end KiwiLean.R007.Gaussian
