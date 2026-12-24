import KiwiLean.S0005.Scaling

/-! S0005. The second-moment lower bound on the measure of a finite union. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open Set ProbabilityTheory MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} {W : ℝ → Ω → ℂ}

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem union_lower {ι : Type*} [Fintype ι] {E : ι → Set Ω} (m : ∀ i, MeasurableSet (E i))
    {a C D : ℝ} (ha : 0 < a) (hc : 0 < C) (hd : 0 < D)
    (first : a * D ≤ ∑ i, μ.real (E i))
    (second : (∑ i, ∑ j, μ.real (E i ∩ E j)) ≤ C * D^2) :
    a^2 / C ≤ μ.real (⋃ i, E i) := by
  let U := ⋃ i, E i
  have mU : MeasurableSet U := MeasurableSet.iUnion m
  let X (i : ι) := (E i).indicator (1 : Ω → ℝ)
  let Y (i j : ι) := (E i ∩ E j).indicator (1 : Ω → ℝ)
  let N (ω : Ω) := ∑ i, X i ω
  let V (ω : Ω) := ∑ i, ∑ j, Y i j ω
  have hX (i : ι) : Integrable (X i) μ := (integrable_const 1).indicator (m i)
  have hY (i j : ι) : Integrable (Y i j) μ := (integrable_const 1).indicator ((m i).inter (m j))
  have hN : Integrable N μ := integrable_finsetSum _ (fun i _ => hX i)
  have hV : Integrable V μ := integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hY i j))
  have n : a*D ≤ ∫ ω, N ω ∂μ := by
    unfold N
    rw [integral_finsetSum _ (fun i _ => hX i)]
    simpa only [X,integral_indicator_one (m _)] using first
  have v : (∫ ω, V ω ∂μ) ≤ C*D^2 := by
    unfold V
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hY i j))]
    simp_rw [integral_finsetSum _ (fun j _ => hY _ j)]
    simpa only [Y,integral_indicator_one ((m _).inter (m _))] using second
  have e (ω : Ω) : V ω = N ω ^ 2 := by
    have H (i j : ι) : Y i j ω = X i ω * X j ω := by
      by_cases hi : ω ∈ E i <;> by_cases hj : ω ∈ E j <;> simp [Y,X,hi,hj]
    simp only [V,N,H,sq,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  let r := a/(C*D)
  have h (ω : Ω) : 2*r*N ω - r^2*V ω ≤ U.indicator (1 : Ω → ℝ) ω := by
    rw [e]
    by_cases hw : ω ∈ U
    · rw [indicator_of_mem hw,Pi.one_apply]
      nlinarith [sq_nonneg (1-r*N ω)]
    · have h' (i : ι) : ω ∉ E i := fun hi => hw (mem_iUnion.mpr ⟨i,hi⟩)
      simp [indicator_of_notMem hw,N,X,h']
  have I := integral_mono ((hN.const_mul (2*r)).sub (hV.const_mul (r^2)))
    ((integrable_const 1).indicator mU) h
  change (∫ ω, 2*r*N ω - r^2*V ω ∂μ) ≤ ∫ ω, U.indicator (1 : Ω → ℝ) ω ∂μ at I
  rw [integral_sub (hN.const_mul (2*r)) (hV.const_mul (r^2)),integral_const_mul,
    integral_const_mul,integral_indicator_one mU] at I
  have hr : 0 < r := by unfold r; positivity
  calc
    _ = 2*r*(a*D) - r^2*(C*D^2) := by unfold r; field_simp; ring
    _ ≤ _ := (sub_le_sub (mul_le_mul_of_nonneg_left n (by positivity))
      (mul_le_mul_of_nonneg_left v (sq_nonneg r))).trans I

#print axioms union_lower
end KiwiLean.S0005.Cut
