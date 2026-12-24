import KiwiLean.P4a.CausalState

/-! Splitting each driver at a deterministic time. Absolute noise times
strictly before the cut are used for prediction; the future contribution
is independent of the entire family of earlier observations. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
noncomputable section

abbrev LineNoise := Lp ℝ 2 (volume : Measure ℝ)

def truncatePast (s : ℝ) (x : LineNoise) : LineNoise :=
  ((Lp.memLp x).indicator (measurableSet_Iio (a := s)).nullMeasurableSet).toLp _

theorem truncatePast_ae (s : ℝ) (x : LineNoise) :
    ⇑(truncatePast s x) =ᵐ[volume] (Iio s).indicator ⇑x :=
  MemLp.coeFn_toLp _

theorem truncatePast_le (s : ℝ) (x : LineNoise) :
    ‖truncatePast s x‖ ≤ ‖x‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [truncatePast_ae s x] with r hr
  rw [hr]
  exact norm_indicator_le_norm_self _ _

def cut (s : ℝ) (x : Driving) : Driving :=
  ⟨fun n ↦ truncatePast s (x n),x.property.mono' fun n ↦ truncatePast_le s (x n)⟩

theorem cut_ae (s : ℝ) (x : Driving) (n : ℕ) :
    ⇑(cut s x n) =ᵐ[volume] (Iio s).indicator ⇑(x n) := truncatePast_ae _ _

theorem cut_past (s : ℝ) (x : Driving) (f : Causal) {t : ℝ} (ht : t ≤ s) :
    ⟪x - cut s x,f.load t⟫ = 0 := by
  rw [lp.inner_eq_tsum]
  refine (tsum_congr ?_).trans (show (∑' _ : ℕ, (0:ℝ)) = 0 by simp)
  intro n
  change ⟪x n - cut s x n,f.coord t n⟫ = 0
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_sub (x n) (cut s x n),cut_ae s x n,f.coord_ae t n] with r ha hb hc
  change ⟪(x n - cut s x n) r,f.coord t n r⟫ = 0
  rw [ha,Pi.sub_apply,hb,hc]
  by_cases h : r < s
  · rw [indicator_of_mem (show r ∈ Iio s from h),sub_self,inner_zero_left]
  rw [past,indicator_of_notMem (show t-r ∉ Ioi 0 from
    not_lt.mpr (sub_nonpos.mpr (ht.trans (le_of_not_gt h)))),inner_zero_right]

variable {Ω ι κ : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem fresh_indep (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (s : ℝ) (x : ι → Driving) (g : κ → Causal) (b : κ → ℝ) (hb : ∀ j, b j ≤ s) :
    IndepFun (fun ω i ↦ J (x i - cut s (x i)) ω)
      (fun ω j ↦ J ((g j).load (b j)) ω) P :=
  Isonormal.eval_indep hJ (fun i ↦ x i - cut s (x i)) (fun j ↦ (g j).load (b j))
    (fun i j ↦ cut_past s (x i) (g j) (hb j))

#print axioms fresh_indep
end
end KiwiLean.P4a
