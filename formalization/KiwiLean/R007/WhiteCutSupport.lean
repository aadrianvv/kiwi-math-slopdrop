import KiwiLean.R007.WhiteResidualCap
/-! An arbitrary local raw white-noise test, after subtraction of its single
exported boundary projection, is orthogonal to the *whole* position field
on the other side. This includes raw Brownian interval indicators. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Real
open scoped ENNReal RealInnerProductSpace
def sheetSupported (S : Set ℝ) (u : Driving) := ∀ᵐ x ∂volume, x∉S → u x=0

theorem restricted_support (S : Set ℝ) (m : MeasurableSet S) (t : ℝ) :
    sheetSupported S (localLoad S m t) := by
  filter_upwards [localLoad_ae S m t] with x h a
  exact h.trans (Set.indicator_of_notMem a _)

theorem disjoint_sheet_inner {S T : Set ℝ} {u v : Driving}
    (hu : sheetSupported S u) (hv : sheetSupported T v) (st : Disjoint S T) : ⟪u,v⟫=0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hu,hv] with x h k
  rw [Real.inner_apply]
  by_cases a : x∈S
  · rw [k (fun z => Set.disjoint_left.mp st a z),zero_mul]
  · rw [h a,mul_zero]

theorem supported_residual {S : Set ℝ} {u p : Driving} (hu : sheetSupported S u)
    (hp : sheetSupported S p) : sheetSupported S (fluxResidual u p) := by
  let a := ⟪u,p⟫ / ⟪p,p⟫
  filter_upwards [hu,hp,Lp.coeFn_sub u (a • p),Lp.coeFn_smul a p] with x h k s m q
  change (u-a • p) x=0
  rw [s];change u x - (a • p) x=0
  rw [m];change u x-a*p x=0
  rw [h q,k q,mul_zero,sub_zero]

theorem full_cut_position (c t : ℝ) :
    load t=localLoad (Iic c) measurableSet_Iic t+localLoad (Ioi c) measurableSet_Ioi t := by
  let A := localLoad (Iic c) measurableSet_Iic t
  let B := localLoad (Ioi c) measurableSet_Ioi t
  apply Lp.ext
  filter_upwards [load_ae t,localLoad_ae (Iic c) measurableSet_Iic t,
    localLoad_ae (Ioi c) measurableSet_Ioi t,Lp.coeFn_add A B] with x f l r a
  rw [f,a];change cusp (x-t)=localLoad (Iic c) measurableSet_Iic t x+localLoad (Ioi c) measurableSet_Ioi t x
  rw [l,r]
  by_cases h : x≤c
  · simp [Set.indicator_of_mem (show x∈Iic c from h),Set.indicator_of_notMem (show x∉Ioi c from not_lt.mpr h)]
  · simp [Set.indicator_of_notMem (show x∉Iic c from h),Set.indicator_of_mem (show x∈Ioi c from lt_of_not_ge h)]

theorem past_residual_middle {c t : ℝ} (h : c≤t) {u : Driving} (hu : sheetSupported (Iic c) u) :
    ⟪fluxResidual u (pastFlux c),load t⟫=0 := by
  rw [full_cut_position c t,inner_add_right,residual_past_transmission _ h,zero_add]
  exact disjoint_sheet_inner (supported_residual hu (restricted_support _ measurableSet_Iic c))
    (restricted_support _ measurableSet_Ioi t) (Set.disjoint_left.mpr fun _ x y => y.not_ge x)

theorem future_residual_middle {c t : ℝ} (h : t≤c) {u : Driving} (hu : sheetSupported (Ioi c) u) :
    ⟪fluxResidual u (endNoise c),load t⟫=0 := by
  rw [full_cut_position c t,inner_add_right,residual_future_transmission _ h,add_zero]
  exact disjoint_sheet_inner (supported_residual hu (restricted_support _ measurableSet_Ioi c))
    (restricted_support _ measurableSet_Iic t) (Set.disjoint_left.mpr fun _ x y => x.not_ge y)
#print axioms past_residual_middle
#print axioms future_residual_middle
end KiwiLean.R007.Gaussian
