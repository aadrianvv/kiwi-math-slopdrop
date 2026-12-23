import KiwiLean.S0012.SpineStationarity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Exact L² norm identity for actual finite-depth limit-uniform averaging.
The numerator is later centered using the independent descendant tests;
this module identifies the true weighted law and denominator. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def generationTestReal (T : Tree) (n : ℕ) (f : Tree→ℝ) : ℝ :=
  ∑ v∈level T n,f (below T v)

theorem measurable_generationTestReal (n : ℕ) {f : Tree→ℝ} (hf : Measurable f) :
    Measurable (fun T=>generationTestReal T n f) := by
  intro A hA
  have E : (fun T=>generationTestReal T n f) ⁻¹' A =
      ⋃ S : Finset Address, {T | level T n=S} ∩ {T | (∑ v∈S,f (below T v))∈A} := by
    ext T
    constructor
    · intro h; exact mem_iUnion.mpr ⟨level T n,rfl,h⟩
    · intro h; obtain ⟨S,hS,hf'⟩:=mem_iUnion.mp h
      change generationTestReal T n f∈A
      unfold generationTestReal; rwa [show level T n=S from hS]
  rw [E]
  exact MeasurableSet.iUnion fun S=>(measurableSet_level_eq n S).inter ((Finset.measurable_sum S fun v _=>hf.comp (measurable_below v)) hA)

def spineAverageReal (w g : Tree→ℝ) (n : ℕ) (T : Tree) : ℝ :=
  generationTestReal T n (fun U=>w U*g U)/generationTestReal T n w

private theorem measurable_averageReal (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g) (n : ℕ) :
    Measurable (spineAverageReal w g n) := (measurable_generationTestReal n (hw.mul hg)).div (measurable_generationTestReal n hw)

/-- The actual weighted-law L² energy equals the GW expectation of the
centered numerator squared / total W, scaled by m^{-n}. -/
theorem spine_depth_L2_identity (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (m : ℝ) (hm : 0<m) (n : ℕ)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hSum : ∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T) :
    ∫⁻ T,ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) =
      ENNReal.ofReal ((m^n)⁻¹)*∫⁻ T,ENNReal.ofReal ((generationTestReal T n (fun U=>w U*g U))^2/generationTestReal T n w) ∂gw ν := by
  let S (T : Tree) := generationTestReal T n w
  let A (T : Tree) := generationTestReal T n (fun U=>w U*g U)
  have hS : Measurable S := measurable_generationTestReal n hw
  have hA : Measurable A := measurable_generationTestReal n (hw.mul hg)
  have hR : Measurable (fun T => ENNReal.ofReal ((A T)^2/S T)) := by fun_prop
  have hAvg : Measurable (fun T=>ENNReal.ofReal ((spineAverageReal w g n T)^2)) := by
    exact ((measurable_averageReal w g hw hg n).pow_const 2).ennreal_ofReal
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw.ennreal_ofReal hAvg]
  change (∫⁻ T,ENNReal.ofReal (w T)*ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂gw ν)=_
  have H : ∀ᵐ T ∂gw ν,ENNReal.ofReal (w T)*ENNReal.ofReal ((spineAverageReal w g n T)^2)=
      ENNReal.ofReal ((m^n)⁻¹)*ENNReal.ofReal ((A T)^2/S T) := by
    filter_upwards [hwp,hSum] with T ht hs
    have hs' : S T=m^n*w T := hs
    have hspos : 0<S T := hs'.symm ▸ mul_pos (pow_pos hm _) ht
    rw [← ENNReal.ofReal_mul ht.le,← ENNReal.ofReal_mul (by positivity)]
    congr 1
    change w T*(A T/S T)^2=(m^n)⁻¹*((A T)^2/S T)
    rw [hs']
    field_simp [hm.ne',ht.ne']
  rw [lintegral_congr_ae H,lintegral_const_mul _ hR]

#print axioms measurable_generationTestReal
#print axioms spine_depth_L2_identity
end
end KiwiLean.S0012
