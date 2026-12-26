import KiwiLean.R033.QuantileCoupling
/-! Genuine joint realization of two specified real laws, with an exact
crossing probability at every threshold. The same seed is used for both
quantiles: it is not an independent-product estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology
def quantUniform : Measure ℝ:=volume.restrict (Ioo 0 1)
instance quantUniform_prob:IsProbabilityMeasure quantUniform:=by
  constructor
  simp [quantUniform,Real.volume_Ioo]
theorem unit_cdf_window {v:ℝ} (hv:0≤v) (v1:v≤1):
    volume (Iic v ∩ Ioo (0:ℝ) 1) = ENNReal.ofReal v:=by
  by_cases eq:v=1
  · subst v
    rw [inter_eq_right.mpr (fun x hx=>hx.2.le),Real.volume_Ioo]
    norm_num
  · have E:Iic v∩Ioo (0:ℝ) 1=Ioc 0 v:=by
      ext t
      constructor
      · exact fun h=>⟨h.2.1,h.1⟩
      · exact fun h=>⟨h.2,h.1,h.2.trans_lt (lt_of_le_of_ne v1 eq)⟩
    rw [E,Real.volume_Ioc,sub_zero]

theorem quantile_law (ν:Measure ℝ) [IsProbabilityMeasure ν]:
    MeasurePreserving (quantVal ν) quantUniform ν:=by
  refine ⟨quant_meas ν,(quantUniform.map (quantVal ν)).ext_of_Iic ν (fun x=>?_)⟩
  rw [Measure.map_apply (quant_meas _) measurableSet_Iic,quantUniform,Measure.restrict_apply ((quant_meas _) measurableSet_Iic)]
  have E:quantVal ν ⁻¹' Iic x ∩ Ioo (0:ℝ) 1=Iic (cdf ν x) ∩ Ioo 0 1:=by
    ext u
    constructor
    · exact fun h=>⟨(quant_le_iff ν h.2 x).mp h.1,h.2⟩
    · exact fun h=>⟨(quant_le_iff ν h.2 x).mpr h.1,h.2⟩
  rw [E,unit_cdf_window (cdf_nonneg _ _) (cdf_le_one _ _),ofReal_cdf]

def crossed (ν ρ:Measure ℝ) (x:ℝ):Set ℝ:={u|quantVal ν u ≤ x ∧ x<quantVal ρ u}
theorem directional_crossing (ν ρ:Measure ℝ) (x:ℝ):
    quantUniform (crossed ν ρ x)=ENNReal.ofReal (cdf ν x-cdf ρ x):=by
  let c:=cdf ν x
  let d:=cdf ρ x
  have E:crossed ν ρ x ∩ Ioo (0:ℝ) 1= Ioc d c ∩ Ioo 0 1:=by
    ext u
    by_cases h:u∈Ioo (0:ℝ) 1
    · have v:=quant_le_iff ν h x
      have r:=quant_le_iff ρ h x
      simp only [Set.mem_inter_iff,h,and_true,crossed,Set.mem_ofPred_eq,Set.mem_Ioc,c,d]
      grind
    · simp [h]
  have mc:MeasurableSet (crossed ν ρ x):=(measurableSet_le (quant_meas _) measurable_const).inter
    (measurableSet_lt measurable_const (quant_meas _))
  rw [quantUniform,Measure.restrict_apply mc,E]
  have eq:volume (Ioc d c ∩ Ioo 0 1)=volume (Ioc d c):=by
    have hu:∀ᵐ u:ℝ ∂volume,u≠1:=volume.ae_ne 1
    apply measure_congr
    filter_upwards [hu] with u hu
    apply propext
    change (u∈Ioc d c ∧ u∈Ioo 0 1) ↔ u∈Ioc d c
    constructor
    · exact And.left
    · exact fun h=>⟨h,(cdf_nonneg ρ x).trans_lt h.1,lt_of_le_of_ne (h.2.trans (cdf_le_one ν x)) hu⟩
  rw [eq,Real.volume_Ioc]
#print axioms quantile_law
#print axioms directional_crossing
end KiwiLean.R033
