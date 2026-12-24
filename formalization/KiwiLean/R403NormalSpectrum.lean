import KiwiLean.R403SpectralCommutant

/-! R403 §4: a normal spectral level is exactly the eigenspace
for the associated one-parameter character. This follows directly
from the actual scalar spectral moments, without supplying that
range characterization separately. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace

namespace KiwiLean.R403.NormalPhase

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [FiniteDimensional ℝ E] in
private theorem charFun_map_height (μ : Measure E) (η : E) (h : ℝ) :
    charFun (μ.map (fun θ => inner ℝ θ η)) h = charFun μ (h • η) := by
  rw [charFun_apply_real, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp [inner_smul_right,mul_comm]

noncomputable def normalCharacter (freq h : ℝ) : ℂ :=
  Complex.exp ((freq*h : ℝ) * Complex.I)

theorem normalCharacter_norm (freq h : ℝ) : ‖normalCharacter freq h‖ = 1 := by
  rw [normalCharacter,Complex.norm_exp,Complex.mul_I_re,Complex.ofReal_im,neg_zero,Real.exp_zero]

omit [FiniteDimensional ℝ E] in
theorem fixed_level_iff_eigen {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (spectral : Spectral P) (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (moments : HasMoments P T) (t0 : T 0 = ContinuousLinearMap.id ℂ H)
    (iso : ∀ y x, ‖T y x‖ = ‖x‖) (η : E) (freq : ℝ) (x : H) :
    P {θ | inner ℝ θ η = freq} x = x ↔
      ∀ h : ℝ, T (h • η) x = normalCharacter freq h • x := by
  let L : Set E := {θ | inner ℝ θ η = freq}
  have Lm : MeasurableSet L := measurableSet_eq_fun (by fun_prop) measurable_const
  obtain ⟨σ, fin, energy, characteristic⟩ := moments x
  let _ : IsFiniteMeasure σ := fin
  let Y : E → ℝ := fun θ => inner ℝ θ η
  have ym : Measurable Y := by fun_prop
  have total : (σ univ).toReal = ‖x‖^2 := by
    have e := characteristic 0
    rw [charFun_zero,t0,ContinuousLinearMap.id_apply,inner_self_eq_norm_sq_to_K] at e
    change σ.real univ = ‖x‖^2
    have er := congrArg (fun z : ℂ => z.re) e
    simpa [RCLike.ofReal_pow, ← Complex.ofReal_pow] using er
  have νfin : IsFiniteMeasure (σ.map Y) := Measure.isFiniteMeasure_map σ Y
  let ν := (σ univ) • (Measure.dirac freq)
  have vf : IsFiniteMeasure ν :=
    ⟨by simp [ν,Measure.smul_apply]⟩
  let _ := νfin
  let _ := vf
  have cf (h : ℝ) : charFun ν h = (‖x‖^2 : ℝ) * normalCharacter freq h := by
    rw [charFun_apply_real]
    simp [ν,integral_smul_measure,integral_dirac,total,normalCharacter,mul_comm]
  have equality :
      σ.map Y = ν ↔ ∀ h : ℝ, ⟪x, T (h • η) x⟫ = (‖x‖^2 : ℝ) * normalCharacter freq h := by
    constructor
    · intro he h
      rw [← characteristic, ← charFun_map_height, show (fun θ => inner ℝ θ η) = Y from rfl, he,cf]
    · intro eq
      apply Measure.ext_of_charFun
      funext h
      rw [cf,show Y = (fun θ => inner ℝ θ η) from rfl,charFun_map_height,characteristic,eq]
  have push_iff : σ.map Y = ν ↔ σ L = σ univ := by
    constructor
    · intro he
      have hh := congrArg (fun m : Measure ℝ => m {freq}) he
      rw [Measure.map_apply ym (measurableSet_singleton freq)] at hh
      change σ L = ν {freq} at hh
      simpa [ν,Measure.smul_apply] using hh
    · intro hh
      have complement : σ Lᶜ = 0 := by
        have en := measure_add_measure_compl (μ := σ) Lm
        rw [hh] at en
        have rr := congrArg ENNReal.toReal en
        rw [ENNReal.toReal_add (measure_ne_top σ _) (measure_ne_top σ _)] at rr
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ _) ENNReal.zero_ne_top).mp (by simp; linarith)
      have aeY : Y =ᵐ[σ] (fun _ => freq) :=
        ae_iff.mpr (by simpa only [L,Y, Set.compl_ofPred] using complement)
      rw [Measure.map_congr aeY,Measure.map_const]
  have contains : P L x = x ↔ σ L = σ univ := by
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top σ L) (measure_ne_top σ univ),
      energy L Lm,total]
    constructor
    · intro e; rw [e]
    · intro e
      have idem : P L (P L x) = P L x := congrArg (fun A : H →L[ℂ] H => A x) (spectral.idempotent Lm)
      have hproj : ⟪x, P L x⟫ = ⟪P L x, P L x⟫ := by
        symm
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (self L Lm).star_eq,idem]
      have h := norm_sub_sq (𝕜 := ℂ) (P L x) x
      rw [inner_re_symm,hproj,inner_self_eq_norm_sq,e] at h
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖P L x-x‖]))
  rw [contains, ← push_iff,equality]
  constructor
  · intro hm h
    let c := normalCharacter freq h
    have hm' : ⟪x, T (h • η) x⟫ = (‖x‖^2 : ℝ) * c := hm h
    have cross : ⟪c • x, T (h • η) x⟫ = (‖x‖^2 : ℝ) := by
      have hc : conj c * c = 1 := by
        rw [mul_comm,Complex.mul_conj', show ‖c‖ = 1 from normalCharacter_norm freq h]
        norm_num
      rw [inner_smul_left,hm']
      calc
        _ = (conj c * c) * (‖x‖^2 : ℝ) := by ring
        _ = _ := by rw [hc,one_mul]
    have hsq := norm_sub_sq (𝕜 := ℂ) (T (h • η) x) (c • x)
    rw [inner_re_symm,cross,norm_smul,iso,show ‖c‖ = 1 from normalCharacter_norm freq h,
      one_mul] at hsq
    change ‖T (h • η) x - c • x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T (h • η) x-c • x‖]))
  · intro eig h
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K]
    rw [mul_comm (normalCharacter freq h)]
    congr 1
    exact (Complex.ofReal_pow ‖x‖ 2).symm

#print axioms fixed_level_iff_eigen

end KiwiLean.R403.NormalPhase
