import Mathlib.Probability.CDF
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! An actual monotone common-uniform coupling for arbitrary real laws.
In particular, atoms in the unstandardized coefficient distribution do
not require a continuity assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology
def quantCut (ν:Measure ℝ) (u:ℝ): Set ℝ := {x|u≤cdf ν x}
def quantVal (ν:Measure ℝ) (u:ℝ):ℝ:=
  if u∈Ioo (0:ℝ) 1 then sInf (quantCut ν u) else 0
theorem quant_le_iff (ν:Measure ℝ) {u:ℝ} (hu:u∈Ioo (0:ℝ) 1) (x:ℝ):
    quantVal ν u ≤ x ↔ u ≤ cdf ν x := by
  let G:=quantCut ν u
  obtain ⟨A,hA⟩:=((tendsto_cdf_atBot ν).eventually_lt_const hu.1).exists
  obtain ⟨B,hB⟩:=((tendsto_cdf_atTop ν).eventually_const_lt hu.2).exists
  have ne:G.Nonempty:=⟨B,hB.le⟩
  have bd:BddBelow G:=⟨A,by
    intro z hz
    change u≤cdf ν z at hz
    by_contra! h
    exact (hA.trans_le hz).not_ge ((monotone_cdf ν) h.le)⟩
  rw [quantVal,ite_eq_left hu]
  change sInf G ≤ x ↔ _
  constructor
  · intro hx
    have H:∀ y, x<y → u≤cdf ν y:=by
      intro y hy
      obtain ⟨z,hz,zy⟩ := exists_lt_of_csInf_lt ne (hx.trans_lt hy)
      exact hz.trans ((monotone_cdf ν) zy.le)
    exact ge_of_tendsto (((cdf ν).right_continuous x).mono Ioi_subset_Ici_self) (eventually_nhdsWithin_of_forall (fun y hy=>H y hy))
  · exact fun h=>csInf_le bd h

theorem quant_meas (ν:Measure ℝ):Measurable (quantVal ν):=by
  apply measurable_of_Iic
  intro x
  let I:=Ioo (0:ℝ) 1
  have E:(quantVal ν ⁻¹' Iic x)=(I∩Iic (cdf ν x))∪(if 0≤x then Iᶜ else ∅):=by
    ext u
    change quantVal ν u ≤ x ↔ (u∈I ∧ u≤cdf ν x) ∨ u∈(if 0≤x then Iᶜ else ∅)
    by_cases h:u∈I
    · by_cases hx:0≤x <;> simp [h,hx,quant_le_iff ν h x]
    · have eq:quantVal ν u=0:=ite_eq_right h
      by_cases hx:0≤x <;> simp [eq,h,hx]
  rw [E]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split_ifs;exact measurableSet_Ioo.compl;exact MeasurableSet.empty)
#print axioms quant_le_iff
#print axioms quant_meas
end KiwiLean.R033
