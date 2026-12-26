import KiwiLean.R033.SecondReferenceRatio
import KiwiLean.R033.IIDCenteredSurvival

/-! Strict negativity at full even degree, relative to the square of stationary survival, for arbitrary negative means. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff



theorem second_negative_equivalent (G : PathLaw stationary) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (m0 : (∫ x, x ∂ν) = 0) (m2 : (∫ x, x^2 ∂ν) = 1)
    {γ : ℝ} (hg : 3 < γ) (mom : Integrable (momentLoad (fun x : ℝ => x) γ) ν)
    {u : ℝ} (up : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k : ℕ =>
      (Measure.infinitePi (fun _ : ℕ => ν)).real ((fun w i => w i - u) ⁻¹' negativeDegree (2*k)) /
      stationaryPrice G k ^ 2) atTop (𝓝 c) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨C,cp,W,wp,ind,raw,_,noise,I,good⟩ :=
    raw_physical_Kac_family F ν (centered_memLp_two m2) m0 m2
      (lt_trans (by norm_num : (0:ℝ) < 3) hg) mom
  let : IsProbabilityMeasure W := wp
  let d := fun k : ℕ => 2*(k+2)
  have grow : Tendsto d atTop atTop := tendsto_atTop_mono
    (fun k => show k ≤ d k by unfold d; omega) tendsto_id
  have even (k) : Even (d k) := ⟨k+2,by unfold d; omega⟩
  have wide (k) : 4 ≤ d k := by unfold d; omega
  obtain ⟨c,pos,lim⟩ := second_reference_ratio F ν (centered_memLp_two m2) m0 m2 W
    raw ind noise good hg cp I grow even wide up zero_lt_one
  obtain ⟨b,bp,st⟩ := centered_stationary_even F G
  let V := Measure.pi fun _ : Fin 3 => W
  let Z := fun n => V.real (symmetricSecondEvent F (terminalCut n) 0 1)
  have scales : Tendsto (fun k => Z (2*k) / stationaryPrice G k ^ 2) atTop (𝓝 (sqrt b)) := by
    refine st.sqrt.congr fun k => ?_
    have eq : centeredBenchmark F (2*k) = Z (2*k)^2 :=
      (centeredBenchmark_eq W ind noise (2*k) 1).symm.trans
        (symmetricSecond_square F W ind noise _ _ _).symm
    rw [eq,show stationaryPrice G k ^ 4 = (stationaryPrice G k ^ 2)^2 by ring,
      ←div_pow,sqrt_sq (div_nonneg measureReal_nonneg (sq_nonneg _))]
  refine ⟨c * sqrt b,mul_pos pos (sqrt_pos.mpr bp),(tendsto_add_atTop_iff_nat 2).mp ?_⟩
  refine (lim.mul ((tendsto_add_atTop_iff_nat 2).mpr scales)).congr ?_
  intro k
  have wh : 2 ≤ terminalCut (d k) := by have := wide k; unfold terminalCut; omega
  have nz : Z (d k) ≠ 0 := (symmetricSecond_zero_pos F W ind noise wh 1).ne'
  let a := (Measure.infinitePi (fun _ : ℕ => ν)).real
    ((fun w i => w i - u) ⁻¹' negativeDegree (d k))
  change a / Z (d k) * (Z (d k) / stationaryPrice G (k+2)^2) = a / stationaryPrice G (k+2)^2
  field_simp [nz]

#print axioms second_negative_equivalent
end KiwiLean.R033
