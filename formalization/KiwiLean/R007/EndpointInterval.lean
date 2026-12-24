import KiwiLean.R007.EndpointIsometry
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! An actual, uniform interval concentration bound for the unconditioned
left endpoint. The first pair has an ordinary density, and independent
suffixes do not enlarge its interval bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

def intervalCap (ν:Measure ℝ) : Prop := ∀a b:ℝ, ν (Icc a b)≤ENNReal.ofReal (b-a)

theorem unitExp_intervalCap : intervalCap unitExp := by
  have P: unitExp ≤ (volume:Measure ℝ) := by
    change volume.withDensity (gammaPDF 1 1) ≤ volume
    calc
      _ ≤ volume.withDensity (1:ℝ→ℝ≥0∞) := by
        apply withDensity_mono
        apply ae_of_all
        intro x
        by_cases hx:0≤x
        · rw [gammaPDF_of_nonneg hx];simp [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
        · rw [gammaPDF_of_neg (lt_of_not_ge hx)];simp
      _ = _ := withDensity_one
  intro a b
  exact (P _).trans_eq Real.volume_Icc

private theorem product_cap {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ν:Measure ℝ) [IsFiniteMeasure ν] (s:Set (Ω×ℝ)) (hs:MeasurableSet s) (L:ℝ)
    (bound:∀x,ν (Prod.mk x ⁻¹' s)≤ENNReal.ofReal L) :
    (μ.prod ν) s≤ENNReal.ofReal L := by
  rw [Measure.prod_apply hs]
  simpa only [lintegral_const,measure_univ,mul_one] using lintegral_mono (μ:=μ) bound

theorem lap_intervalCap : intervalCap ((unitExp.prod unitExp).map lap) := by
  intro a b
  rw [Measure.map_apply measurable_lap measurableSet_Icc]
  apply product_cap unitExp unitExp _ (measurableSet_Icc.preimage measurable_lap) (b-a)
  intro x
  have E:Prod.mk x ⁻¹' (lap ⁻¹' Icc a b)=Icc (x-b) (x-a) := by
    ext y;change (a≤x-y ∧ x-y≤b)↔(x-b≤y ∧ y≤x-a);constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  rw [E,show b-a=(x-a)-(x-b) by ring]
  exact unitExp_intervalCap _ _

theorem add_indep_intervalCap {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X Y:Ω→ℝ) (hX:Measurable X) (hY:Measurable Y) (I:IndepFun X Y μ) (cap:intervalCap (μ.map Y)) :
    intervalCap (μ.map (fun x=>X x+Y x)) := by
  let G:ℝ×ℝ→ℝ:=fun z=>z.1+z.2
  have g : Measurable G := measurable_fst.add measurable_snd
  let H:Ω→ℝ×ℝ:=fun x=>(X x,Y x)
  have hH : Measurable H := hX.prodMk hY
  have E: (fun x=>X x+Y x)=G ∘ H := rfl
  rw [E,←Measure.map_map g hH,I.map_prod_eq_prod_map_map hX.aemeasurable hY.aemeasurable]


  intro a b
  rw [Measure.map_apply g measurableSet_Icc]
  apply product_cap _ _ _ (measurableSet_Icc.preimage g) (b-a)
  intro x
  have E':Prod.mk x ⁻¹' (G ⁻¹' Icc a b)=Icc (a-x) (b-x) := by
    ext y;change (a≤x+y ∧ x+y≤b)↔(a-x≤y ∧ y≤b-x);constructor <;> intro H <;> constructor <;> linarith [H.1,H.2]
  rw [E',show b-a=(b-x)-(a-x) by ring]
  exact cap _ _

#print axioms lap_intervalCap
#print axioms add_indep_intervalCap
end KiwiLean.R007.BlockFourier
