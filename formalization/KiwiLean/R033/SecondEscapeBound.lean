import KiwiLean.R033.SecondEscapeConfig
import KiwiLean.R033.TransferScales
import KiwiLean.R033.SechBrownianQuarter

/-! Under a negative mean, the two retained tests suffice to
prevent loss of mass relative to unsoftened survival. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal Topology

theorem second_escape_power (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {μ : ℝ} (mp : 0 ≤ μ) {ε : ℝ} (ep : 0 < ε) :
    ∃ p D : ℝ, 1 < p ∧ 0 ≤ D ∧ ∀ {n : ℕ}, 2 ≤ terminalCut n → Even n → ∀ η : ℝ,
      let V := Measure.pi fun _ : Fin 3 => W
      V.real ((physicalDriftWord F n μ ⁻¹' negativeDegree n) \ secondPowerEvent F (terminalCut n) p D) ≤
        ε * V.real (symmetricSecondEvent F (terminalCut n) 0 η) := by
  obtain ⟨p,r,_,pp,rp,ru,u,expo,gap⟩ :=
    transfer_parameter_range hg (by norm_num : (13:ℝ)/48 < 1/3)
  obtain ⟨s,sp,su,powid⟩ := dyadic_level_factor (show 13/8 < 2*r by linarith only [u,gap])
  obtain ⟨A,_,budget⟩ := escape_moment_budget F ν H m2 W raw noise bp I (zero_le_one.trans pp.le)
    (by norm_num : (0:ℝ) ≤ 13/8) rp expo
  obtain ⟨L⟩ := path_exists continuous_stationary_reference
  obtain ⟨b,hb,rate⟩ := sech_rate_bracket L
  obtain ⟨K,C,kp,cp,config⟩ := second_one_config L ⟨b,hb.2,rate⟩ F W ind noise good mp rp ru
  obtain ⟨D,dn,mesh⟩ := escape_algebraic_mesh pp
  have sn := secondCost_pos mp
  obtain ⟨U,up,base⟩ := second_power_price F W ind noise pp (mul_nonneg sn.le dn)
  let T := K*C*3^(13/8:ℝ)*A/(1-s)
  have tail : Tendsto (fun k : ℕ => s^k*exp T*U) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one sp.le su).mul_const (exp T)).mul_const U
  obtain ⟨k,small⟩ := (tail.eventually_le_const ep).exists
  refine ⟨p,secondCost μ*(2^k*D),pp,by positivity,?_⟩
  intro n wh even η V
  let h := terminalCut n
  let v := escapeLevel h p
  let M := escapeMoment F W n
  let w := fun i => transferSlotBudget K C (13/8) r (v i) (M i)
  let Z := V.real (secondPowerEvent F h p (secondCost μ * D))
  let Bn := physicalDriftWord F n μ ⁻¹' negativeDegree n
  let G := escapeGrades F n p
  have zp : 0 < Z := second_power_positive F W ind noise wh p (mul_nonneg sn.le dn)
  have wn (i) : 0 ≤ w i := escape_budget_nonneg kp.le cp.le (escapeLevel_pos ..)
    (escapeMoment_nonneg ..) ..
  obtain ⟨int,cost⟩ := budget even
  have sum : (∑ i, w i/(1-s)) ≤ T := escape_weight_sum kp.le cp.le su cost
  have bd := original_large_configs V Bn G w wn sp.le su zp k
    (fun m u _ => config dn wh even int (mesh wh) powid m u)
  have full : ∀ᵐ z ∂V, ∀ i : Fin 3, ∀ j, fullPrimitiveMatch F (2^j) (z i j) :=
    ae_all_iff.mpr (fun i =>
      (measurePreserving_eval (fun _ : Fin 3 => W) i).quasiMeasurePreserving.ae good)
  have sub : (Bn \ secondPowerEvent F h p (secondCost μ*(2^k*D))) ≤ᵐ[V] {z | z ∈ Bn ∧ hasLarge k (G z)} := by
    filter_upwards [full] with z hz
    rintro ⟨pass,fail⟩
    exact ⟨pass,Classical.byContradiction fun no =>
      fail (second_no_large F mp wh even dn (mesh wh) hz pass k no)⟩
  have top := (div_le_iff₀ zp).mp (bd.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr sum) (pow_nonneg sp.le k)))
  refine (ENNReal.toReal_mono (measure_ne_top V _) (measure_mono_ae sub)).trans (top.trans ?_)
  refine (mul_le_mul_of_nonneg_left (base wh η) (by positivity : 0 ≤ s^k*exp T)).trans ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right small measureReal_nonneg

theorem second_escape_bound (F : FBM.{0} (1/2)) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : MemLp (fun x : ℝ => x) 2 ν) (m2 : (∫ x, x^2 ∂ν) = 1)
    (W : Measure (DyadicWorld F)) [IsProbabilityMeasure W]
    (raw : MeasurePreserving (ordinaryPhysicalStream F) W (Measure.infinitePi (fun _ : ℕ => ν)))
    (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (good : ∀ᵐ w ∂W, ∀ i : ℕ, fullPrimitiveMatch F (2^i) (w i))
    {γ B : ℝ} (hg : 3 < γ) (bp : 0 < B)
    (I : ∀ i : ℕ, Integrable (fun z : DyadicWorld F => physicalMark F (2^i) (z i)^2) W ∧
      (∫ z, physicalMark F (2^i) (z i)^2 ∂W) ≤ B/((i:ℝ)+1)^γ)
    {μ : ℝ} (mp : 0 ≤ μ) {η ε : ℝ} (hp : 0 < η) (ep : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ᶠ n : ℕ in atTop, Even n →
      let V := Measure.pi fun _ : Fin 3 => W
      V.real ((physicalDriftWord F n μ ⁻¹' negativeDegree n) \
        symmetricSecondEvent F (terminalCut n) L η) ≤
        ε * V.real (symmetricSecondEvent F (terminalCut n) 0 η) := by
  obtain ⟨p,D,pp,dn,power⟩ :=
    second_escape_power F ν H m2 W raw ind noise good hg bp I mp (half_pos ep)
  filter_upwards [second_excess_price F W ind noise pp dn hp (half_pos ep)] with L excess
  filter_upwards [evenQuarter_tendsto.eventually_ge_atTop 2] with n wh
  intro even V
  let h := terminalCut n
  let A := physicalDriftWord F n μ ⁻¹' negativeDegree n
  let E := secondPowerEvent F h p D
  let S := symmetricSecondEvent F h L η
  have sub : A \ S ⊆ (A \ E) ∪ (E \ S) := by
    rintro z ⟨a,s⟩
    by_cases g : z ∈ E
    · exact Or.inr ⟨g,s⟩
    exact Or.inl ⟨a,g⟩
  refine (measureReal_mono (μ:=V) sub).trans ((measureReal_union_le ..).trans ?_)
  exact (add_le_add (power wh even η) (excess (h:=terminalCut n) wh)).trans_eq (by rw [←add_mul,add_halves])

#print axioms second_escape_power
#print axioms second_escape_bound
end KiwiLean.R033
