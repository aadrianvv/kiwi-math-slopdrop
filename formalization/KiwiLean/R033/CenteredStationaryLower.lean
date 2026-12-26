import KiwiLean.R033.CenteredReference
import KiwiLean.R033.WindowExcision
import KiwiLean.P4b.FBMExistence

/-! The iid probability is bounded below by the fourth power of the
stationary sech persistence probability at the logarithmic horizon.
No coupled space appears in the hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem centered_stationary_lower (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    (G : PathLaw stationary) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n : ℕ in atTop, Even n →
      b * (survival G.samples G.μ (log (terminalScale n) - log 2))^4 ≤
        (Measure.infinitePi (fun _ : ℕ => ν)).real (negativeDegree n) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨C,cp,W,wp,ind,raw,_,noise,I,good⟩ :=
    raw_physical_Kac_family F ν H m0 m2 (lt_trans (by norm_num : (0:ℝ) < 3) hg) mom
  let : IsProbabilityMeasure W := wp
  let d := fun k : ℕ => 2*k+4
  have grow : Tendsto d atTop atTop := tendsto_atTop_mono (fun k => show k ≤ d k by unfold d; omega)
    tendsto_id
  have even (k) : Even (d k) := ⟨k+2,by unfold d; omega⟩
  have wide (k) : 4 ≤ d k := by unfold d; omega
  obtain ⟨b,bp,low⟩ := centered_reference_lower F ν H m0 m2 W raw ind noise good hg cp I
    grow even wide zero_lt_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 low
  refine ⟨b,bp,?_⟩
  filter_upwards [eventually_ge_atTop (2*N+4)] with n hn
  rintro ⟨k,e⟩
  have lo := hN (k-2) (by omega)
  rw [show d (k-2) = n by unfold d; omega] at lo
  apply le_trans _ lo
  apply mul_le_mul_of_nonneg_left _ bp.le
  let R := terminalScale n
  let S := Icc (log 2) (log R)
  have h2 : 2 ≤ terminalCut n := by unfold terminalCut; omega
  have two : (0:ℝ) < 2 := by norm_num
  have ab : 2 < R := by
    have hh : (2:ℝ) ≤ terminalCut n := by exact_mod_cast h2
    unfold R terminalScale
    linarith
  have lt := log_le_log two ab.le
  obtain ⟨Q,law⟩ := physical_common_wall_law F W ind noise (terminalCut n)
  have wall := (law S (nonempty_Icc.mpr lt) (fun _ => 0) continuous_const).2
  have bound := window_interval_lower G two.le ab Q (log 2) (sub_nonneg.mpr lt)
  rw [add_sub_cancel] at bound
  unfold symmetricFourEvent
  simp only [zero_mul]
  exact (pow_le_pow_left₀ measureReal_nonneg bound 4).trans_eq wall.symm

#print axioms centered_stationary_lower
end KiwiLean.R033
