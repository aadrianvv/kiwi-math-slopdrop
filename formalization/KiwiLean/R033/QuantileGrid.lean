import KiwiLean.R033.QuantileLaw
import Mathlib.Algebra.Order.Floor.Semiring
/-! An effective strong coupling from a finite grid of CDF comparisons.
This proof works for arbitrary atomic coefficient laws. The central bad
probability is bounded by the number of grid sites times twice the
Kolmogorov error; the two original marginal tails are added exactly. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal BigOperators
def cutGrid (R h:ℝ) (i:ℕ):ℝ:=(i:ℝ)*h-R
theorem grid_separates {R h a b:ℝ} {M:ℕ} (hh:0<h) (Ra:-R≤a) (aR:a≤R)
    (wide:h<b-a) (size:2*R≤(M:ℝ)*h):
    ∃i:Fin (M+1), a≤cutGrid R h i ∧ cutGrid R h i < b:=by
  let v:ℝ:=(a+R)/h
  have vn:0≤v:=div_nonneg (by linarith only [Ra]) hh.le
  have cap:v≤(M:ℝ):=(div_le_iff₀ hh).mpr (by linarith only [size,aR])
  let j:=⌈v⌉₊
  have jM:j≤M:=Nat.ceil_le.mpr cap
  refine ⟨⟨j,by omega⟩,?_,?_⟩
  · have H:v*h≤(j:ℝ)*h:=mul_le_mul_of_nonneg_right (Nat.le_ceil _) hh.le
    dsimp only [v] at H;rw [div_mul_cancel₀ _ hh.ne'] at H
    exact (le_sub_iff_add_le).mpr H
  · have V:v*h=a+R:=div_mul_cancel₀ _ hh.ne'
    have H:=mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one vn) hh
    dsimp only [cutGrid]
    change (j:ℝ)*h-R<b
    linarith only [H,V,wide]

theorem quantile_grid_error (ν ρ:Measure ℝ) [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (M:ℕ) {R h e:ℝ} (hh:0<h) (cap:2*R≤(M:ℝ)*h)
    (kd:∀i:Fin (M+1),|cdf ν (cutGrid R h i)-cdf ρ (cutGrid R h i)|≤e):
    quantUniform.real {u|h< |quantVal ν u-quantVal ρ u|} ≤
      ν.real {x:ℝ|R< |x|}+ρ.real {x:ℝ|R< |x|}+2*(M+1)*e:=by
  let g:=fun i:Fin (M+1)=>cutGrid R h i
  let E:=fun i:Fin (M+1)=>crossed ν ρ (g i)∪crossed ρ ν (g i)
  let A:=fun μ:Measure ℝ=>(quantVal μ) ⁻¹' {x:ℝ|R< |x|}
  have X(i:Fin (M+1)):quantUniform.real (E i)≤2*e:=by
    obtain ⟨lo,hi⟩:=abs_le.mp (kd i)
    have ep:0≤e:=(abs_nonneg _).trans (kd i)
    apply (measureReal_union_le _ _).trans
    unfold Measure.real
    rw [directional_crossing,directional_crossing,ENNReal.toReal_ofReal',ENNReal.toReal_ofReal']
    change max _ 0+max _ 0≤2*e
    linarith only [max_le hi ep,max_le (show cdf ρ (g i)-cdf ν (g i)≤e by linarith only [lo]) ep]
  have Ee:quantUniform.real (⋃i,E i) ≤ 2*((M:ℝ)+1)*e:=by
    apply (measureReal_iUnion_fintype_le E).trans
    apply (Finset.sum_le_sum (fun i _=>X i)).trans_eq
    simp;ring
  have pre (μ:Measure ℝ) [IsProbabilityMeasure μ]:quantUniform.real (A μ)=μ.real {x:ℝ|R< |x|}:=by
    exact congrArg ENNReal.toReal ((quantile_law μ).measure_preimage (measurableSet_lt measurable_const continuous_abs.measurable).nullMeasurableSet)
  have incl:{u|h< |quantVal ν u-quantVal ρ u|}⊆(A ν∪A ρ)∪⋃i,E i:=by
    intro u hu
    by_cases v:u∈A ν
    · exact Or.inl (Or.inl v)
    by_cases r:u∈A ρ
    · exact Or.inl (Or.inr r)
    right
    change ¬ R < |quantVal ν u| at v
    change ¬ R < |quantVal ρ u| at r
    have lowν:=abs_le.mp (le_of_not_gt v)
    have lowρ:=abs_le.mp (le_of_not_gt r)
    change h< |quantVal ν u-quantVal ρ u| at hu
    rcases le_total (quantVal ν u) (quantVal ρ u) with up|down
    · rw [abs_of_nonpos (sub_nonpos.mpr up)] at hu
      obtain ⟨i,a,b⟩:=grid_separates hh lowν.1 lowν.2 (by linarith only [hu] : h<quantVal ρ u-quantVal ν u) cap
      exact mem_iUnion.mpr ⟨i,Or.inl ⟨a,b⟩⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr down)] at hu
      obtain ⟨i,a,b⟩:=grid_separates hh lowρ.1 lowρ.2 hu cap
      exact mem_iUnion.mpr ⟨i,Or.inr ⟨a,b⟩⟩
  apply ((measureReal_mono incl).trans (measureReal_union_le _ _)).trans
  apply add_le_add _ Ee
  simpa only [pre] using (measureReal_union_le (μ:=quantUniform) (A ν) (A ρ))
#print axioms quantile_grid_error
end KiwiLean.R033
