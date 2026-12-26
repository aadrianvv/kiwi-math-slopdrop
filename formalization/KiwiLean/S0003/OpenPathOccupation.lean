import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! For every continuous path, including the two endpoints of the observing
interval, zero time in an open obstacle means actual avoidance. Penalized
vacancy converges to the exact original path indicator; no regularity of
the obstacle boundary, local time, or Markov property is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
variable {M:Type*} [TopologicalSpace M]

theorem open_zero_occupation_iff {T:ℝ} (tp:0<T) (x:ℝ→M) (cont:ContinuousOn x (Icc 0 T))
    (U:Set M) (op:IsOpen U):
    volume (Icc 0 T ∩ x ⁻¹' U)=0 ↔ ∀t∈Icc 0 T,x t∉U := by
  constructor
  · intro price t ht hit
    have N : x ⁻¹' U ∈ 𝓝[Icc 0 T] t := cont t ht (op.mem_nhds hit)
    obtain ⟨V,Vn,sub⟩:=mem_nhdsWithin_iff_exists_mem_nhds_inter.mp N
    obtain ⟨O,ov,oo,to'⟩:=mem_nhds_iff.mp Vn
    have cl : t∈closure (Ioo (0:ℝ) T) := (closure_Ioo tp.ne).symm ▸ ht
    have ne := mem_closure_iff_nhds.mp cl O (oo.mem_nhds to')
    have pos := (oo.inter isOpen_Ioo).measure_pos (μ:=volume) ne
    have incl : O ∩ Ioo (0:ℝ) T ⊆ Icc 0 T ∩ x ⁻¹' U :=
      fun q h=> ⟨Ioo_subset_Icc_self h.2,sub ⟨ov h.1,Ioo_subset_Icc_self h.2⟩⟩
    exact (pos.trans_le (measure_mono incl)).ne' price
  · intro miss
    have blank : Icc 0 T ∩ x ⁻¹' U=∅ := eq_empty_iff_forall_notMem.mpr
      fun t h=>miss t h.1 h.2
    rw [blank,measure_empty]

open scoped Classical in
theorem soft_open_vacancy_limit {T:ℝ} (tp:0<T) (x:ℝ→M) (cont:ContinuousOn x (Icc 0 T))
    (U:Set M) (op:IsOpen U):
    let q:=volume.real (Icc 0 T ∩ x ⁻¹' U)
    Tendsto (fun n:ℕ=>(Real.exp (-q))^n) atTop
      (𝓝 (if ∀t∈Icc 0 T,x t∉U then (1:ℝ) else 0)) := by
  intro q
  by_cases miss:∀t∈Icc 0 T,x t∉U
  · have zz:= (open_zero_occupation_iff tp x cont U op).mpr miss
    simp only [q,Measure.real,zz,ENNReal.toReal_zero,neg_zero,exp_zero,one_pow,ite_eq_left miss]
    exact tendsto_const_nhds
  · rw [ite_eq_right miss]
    have notz : volume (Icc 0 T ∩ x ⁻¹' U)≠0 := fun z=>miss ((open_zero_occupation_iff tp x cont U op).mp z)
    have fin : volume (Icc 0 T ∩ x ⁻¹' U)<⊤ :=
      (measure_mono inter_subset_left).trans_lt isCompact_Icc.measure_lt_top
    have pos : 0<q := ENNReal.toReal_pos notz fin.ne
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (neg_lt_zero.mpr pos))

#print axioms open_zero_occupation_iff
#print axioms soft_open_vacancy_limit
end KiwiLean.S0003
