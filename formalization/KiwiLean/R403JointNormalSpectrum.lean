import KiwiLean.R403NormalSpectrum

/-! R403 Part II: the joint normal eigenspace is the range of the actual
spectral cut at a prescribed normal frequency. Works for every finite
dimensional normal space, not just for individual normal lines. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ComplexConjugate ComplexInnerProductSpace

namespace KiwiLean.R403.NormalPhase

variable {E G H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem charFun_map_adjoint (μ : Measure E) (q : G →L[ℝ] E) (h : G) :
    charFun (μ.map q.adjoint) h = charFun μ (q h) := by
  rw [charFun_apply,charFun_apply,integral_map (by fun_prop) (by fun_prop)]
  simp [ContinuousLinearMap.adjoint_inner_left]

noncomputable def jointCharacter (freq h : G) : ℂ :=
  Complex.exp ((↑(inner ℝ freq h)) * Complex.I)

omit [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] in
theorem jointCharacter_norm (freq h : G) : ‖jointCharacter freq h‖ = 1 := by
  simp [jointCharacter,Complex.norm_exp]

theorem joint_level_iff_eigen {P : Set E → H →L[ℂ] H} {T : E → H →L[ℂ] H}
    (spectral : Spectral P) (self : ∀ A, MeasurableSet A → IsSelfAdjoint (P A))
    (moments : HasMoments P T) (t0 : T 0 = ContinuousLinearMap.id ℂ H)
    (iso : ∀ y x, ‖T y x‖ = ‖x‖) (q : G →L[ℝ] E) (freq : G) (x : H) :
    P {θ | q.adjoint θ = freq} x = x ↔
      ∀ h : G, T (q h) x = jointCharacter freq h • x := by
  let L : Set E := {θ | q.adjoint θ = freq}
  have Lm : MeasurableSet L := measurableSet_eq_fun (by fun_prop) measurable_const
  obtain ⟨σ, fin, energy, characteristic⟩ := moments x
  let _ : IsFiniteMeasure σ := fin
  let Y : E → G := fun θ => q.adjoint θ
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
  have cf (h : G) : charFun ν h = (‖x‖^2 : ℝ) * jointCharacter freq h := by
    rw [charFun_apply]
    simp [ν,integral_smul_measure,integral_dirac,total,jointCharacter,mul_comm]
  have equality :
      σ.map Y = ν ↔ ∀ h : G, ⟪x, T (q h) x⟫ = (‖x‖^2 : ℝ) * jointCharacter freq h := by
    constructor
    · intro he h
      rw [← characteristic, ← charFun_map_adjoint σ q h, show ⇑q.adjoint = Y from rfl, he,cf]
    · intro eq
      apply Measure.ext_of_charFun
      funext h
      rw [cf,show Y = ⇑q.adjoint from rfl,charFun_map_adjoint,characteristic,eq]
  have push_iff : σ.map Y = ν ↔ σ L = σ univ := by
    constructor
    · intro he
      have hh := congrArg (fun m : Measure G => m {freq}) he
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
    let c := jointCharacter freq h
    have hm' : ⟪x, T (q h) x⟫ = (‖x‖^2 : ℝ) * c := hm h
    have cross : ⟪c • x, T (q h) x⟫ = (‖x‖^2 : ℝ) := by
      have hc : conj c * c = 1 := by
        rw [mul_comm,Complex.mul_conj', show ‖c‖ = 1 from jointCharacter_norm freq h]
        norm_num
      rw [inner_smul_left,hm']
      calc
        _ = (conj c * c) * (‖x‖^2 : ℝ) := by ring
        _ = _ := by rw [hc,one_mul]
    have hsq := norm_sub_sq (𝕜 := ℂ) (T (q h) x) (c • x)
    rw [inner_re_symm,cross,norm_smul,iso,show ‖c‖ = 1 from jointCharacter_norm freq h,
      one_mul] at hsq
    change ‖T (q h) x - c • x‖ ^ 2 = ‖x‖ ^ 2 - 2 * ‖x‖ ^ 2 + ‖x‖ ^ 2 at hsq
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖T (q h) x-c • x‖]))
  · intro eig h
    rw [eig,inner_smul_right,inner_self_eq_norm_sq_to_K]
    rw [mul_comm (jointCharacter freq h)]
    congr 1
    exact (Complex.ofReal_pow ‖x‖ 2).symm

#print axioms joint_level_iff_eigen

end KiwiLean.R403.NormalPhase
