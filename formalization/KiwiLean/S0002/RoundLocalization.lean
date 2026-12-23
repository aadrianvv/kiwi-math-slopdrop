import KiwiLean.S0002.FirstModeProjection
import KiwiLean.S0002.FirstFrame
import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Spectral localization for the actual centrally symmetric loop in Euclidean
three-space. Neither vanishing Fourier coefficients nor closeness to a
specified great circle is assumed of the loop. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Finset Pullback
open scoped Interval Topology RealInnerProductSpace
abbrev E3 := EuclideanSpace ℝ (Fin 3)
def component (c : RoundSpeedLoop E3) (i : Fin 3) (x : ℝ) := c.curve x i
def residual (c : RoundSpeedLoop E3) (i : Fin 3) := firstRemainder (component c i)
def ellipseCoef₁ (c : RoundSpeedLoop E3) : E3 :=
  WithLp.toLp 2 fun i ↦ (firstPair (component c i)).1
def ellipseCoef₂ (c : RoundSpeedLoop E3) : E3 :=
  WithLp.toLp 2 fun i ↦ (firstPair (component c i)).2
def ellipse (c : RoundSpeedLoop E3) (x : ℝ) := cos x • ellipseCoef₁ c+sin x • ellipseCoef₂ c

private lemma comp_ac (c : RoundSpeedLoop E3) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (component c i) 0 period :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval c.ac

private lemma comp_anti (c : RoundSpeedLoop E3) (i : Fin 3) :
    Function.Antiperiodic (component c i) π := fun t ↦ by
  dsimp [component];rw [c.anti];rfl

private lemma comp_deriv (c : RoundSpeedLoop E3) (i : Fin 3) :
    deriv (component c i)=ᵐ[dμ] (fun t ↦ deriv c.curve t i) := by
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t≠0 := by intro z;rw [z,norm_zero] at ht;exact c.pos.ne ht
  have h := (differentiableAt_of_deriv_ne_zero hn).hasDerivAt
  exact ((PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t h).deriv

private lemma comp_energy (c : RoundSpeedLoop E3) (i : Fin 3) : MemLp (deriv (component c i)) 2 dμ := by
  apply MemLp.of_bound (stronglyMeasurable_deriv _).aestronglyMeasurable c.speed
  filter_upwards [c.speed_ae,comp_deriv c i] with t ht he
  rw [he,←ht]
  exact PiLp.norm_apply_le _ _

private lemma sq_int {f : ℝ→ℝ} (h : MemLp f 2 dμ) :
    IntervalIntegrable (fun x ↦ f x^2) volume 0 period :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr h.integrable_sq

/-- Exact normalization of total round kinetic and position integrals,
for genuine AC sphere curves of constant positive round speed. -/
theorem round_parseval_data (c : RoundSpeedLoop E3) :
    (∑i : Fin 3,∫ t in (0:ℝ)..period,(deriv (component c i) t)^2)=period*c.speed^2 ∧
    (∑i : Fin 3,∫ t in (0:ℝ)..period,component c i t^2)=period := by
  constructor
  · rw [←intervalIntegral.integral_finsetSum (fun i _ ↦ sq_int (comp_energy c i))]
    calc
      _ = ∫ _ in (0:ℝ)..period,c.speed^2 := by
        apply intervalIntegral.integral_congr_ae_restrict
        rw [uIoc_of_le (by positivity)]
        have all : ∀ᵐ t ∂dμ,∀i,deriv (component c i) t=deriv c.curve t i :=
          (ae_all_iff).mpr (comp_deriv c)
        filter_upwards [all,c.speed_ae] with t ht hv
        simp_rw [ht,←EuclideanSpace.real_norm_sq_eq,hv]
      _ = _ := by simp
  · rw [←intervalIntegral.integral_finsetSum (fun i _ ↦ sq_int (hL2_of_ac (comp_ac c i)))]
    calc
      _ = ∫ _ in (0:ℝ)..period,(1:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t _;dsimp [component];rw [←EuclideanSpace.real_norm_sq_eq,c.unit];norm_num
      _ = _ := by simp

/-- True round energy excess controls the H¹ difference from the explicitly
integrated first ellipse, summed over all actual coordinates. -/
theorem round_loop_H1 (c : RoundSpeedLoop E3) :
    (∑i : Fin 3,((∫ t in (0:ℝ)..period,(deriv (residual c i) t)^2)+
       (∫ t in (0:ℝ)..period,residual c i t^2))) ≤ (5/3:ℝ)*period*(c.speed^2-1) := by
  obtain ⟨A,B⟩ := round_parseval_data c
  have H := sum_le_sum (s:=univ) (fun (i : Fin 3) _ ↦ first_ellipse_controls_round_excess
    (component c i) (comp_ac c i) (comp_energy c i) (comp_anti c i))
  dsimp only at H
  rw [←mul_sum,sum_sub_distrib,A,B] at H
  exact H.trans_eq (by ring)

private theorem Rdata (c : RoundSpeedLoop E3) (i : Fin 3) :
    AbsolutelyContinuousOnInterval (residual c i) 0 period ∧
    MemLp (deriv (residual c i)) 2 dμ ∧ Function.Antiperiodic (residual c i) π := by
  let f := component c i
  let p := firstMode f
  let a := firstPair f
  let v := harmonic 1 (derivative 1 a)
  have pd (t : ℝ) : HasDerivAt p (v t) t := harmonic_derivative _ _ _
  have pc : ContDiff ℝ 1 p := by unfold p firstMode harmonic;fun_prop
  have vc : ContDiff ℝ 1 v := by unfold v harmonic;fun_prop
  have pa := pc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have va := vc.contDiffOn.absolutelyContinuousOnInterval (a:=0) (b:=period)
  have ed : deriv (residual c i) =ᵐ[dμ] (fun t ↦ deriv f t-v t) := by
    change ∀ᵐ x ∂volume.restrict (Ioc 0 period),deriv (residual c i) x=deriv f x-v x
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(comp_ac c i).ae_differentiableAt] with x hx hx'
    have hmem : x∈uIcc 0 period := by rw [uIcc_of_le (by positivity)];exact ⟨hx'.1.le,hx'.2⟩
    exact ((hx hmem).hasDerivAt.sub (pd x)).deriv
  refine ⟨(comp_ac c i).sub pa,((comp_energy c i).sub (hL2_of_ac va)).ae_eq ed.symm,?_⟩
  intro t
  change f (t+π)-harmonic 1 a (t+π)= -(f t-harmonic 1 a t)
  rw [show f (t+π)= -f t from comp_anti c i t]
  simp [harmonic,cos_add_pi,sin_add_pi];ring

/-- Uniform displacement of the actual sphere curve from its first ellipse
at every time. The constant follows from the antipodal half-period pointwise
bound and sharp Fourier coercivity, without assuming a minimizing curve. -/
theorem round_loop_uniform (c : RoundSpeedLoop E3) {t : ℝ} (ht : t∈Icc 0 period) :
    ‖c.curve t-ellipse c t‖^2 ≤ (5/12:ℝ)*period^2*(c.speed^2-1) := by
  have e (i : Fin 3) : (c.curve t-ellipse c t) i = residual c i t := by
    change c.curve t i-(cos t*(firstPair (component c i)).1+sin t*(firstPair (component c i)).2)=_
    unfold residual firstRemainder firstMode harmonic; simp;ring
  have each (i : Fin 3) : 4*(residual c i t)^2≤period*
      ((∫ t in (0:ℝ)..period,(deriv (residual c i) t)^2)+(∫ t in (0:ℝ)..period,residual c i t^2)) := by
    obtain ⟨A,B,C⟩ := Rdata c i
    have H := antipodal_sup (residual c i) A B C ht
    have Z := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=period) (by positivity)
      (fun x _ ↦ sq_nonneg (residual c i x))
    exact H.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right Z) (by positivity))
  have H := sum_le_sum (s:=univ) (fun (i : Fin 3) _ ↦ each i)
  rw [←mul_sum,←mul_sum] at H
  have nr := round_loop_H1 c
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [e]
  have P := mul_le_mul_of_nonneg_left nr (show 0≤period by positivity)
  nlinarith only [H,P]

#print axioms round_loop_uniform

/-- For *each actual near-round-energy loop* an orthonormal reference circle
is selected from the three sampled values of its integrated first ellipse.
No plane is supplied as a hypothesis. -/
theorem round_loop_near_true_circle (c : RoundSpeedLoop E3) {d : ℝ} (hd : 0≤d) (hsmall : d≤1/100)
    (exc : (5/12:ℝ)*period^2*(c.speed^2-1)≤d^2) :
    ∃ (e₁ e₂ : E3),‖e₁‖=1 ∧ ‖e₂‖=1 ∧ ⟪e₁,e₂⟫_ℝ=0 ∧
      ‖ellipseCoef₁ c-e₁‖≤d ∧ ‖ellipseCoef₂ c-e₂‖≤15*d ∧
      ∀t∈Icc (0:ℝ) period, ‖c.curve t-(cos t • e₁+sin t • e₂)‖≤17*d := by
  let A := ellipseCoef₁ c
  let B := ellipseCoef₂ c
  have P : 0<period := by positivity
  have sup (t : ℝ) (ht : t∈Icc 0 period) : ‖c.curve t-ellipse c t‖≤d :=
    (sq_le_sq₀ (norm_nonneg _) hd).mp ((round_loop_uniform c ht).trans exc)
  have samples (t : ℝ) (ht : t∈Icc 0 period) : |‖ellipse c t‖-1|≤d := by
    have H := abs_norm_sub_norm_le (ellipse c t) (c.curve t)
    rw [c.unit,norm_sub_rev] at H
    exact H.trans (sup t ht)
  have a : |‖A‖-1|≤d := by simpa [ellipse,A] using samples 0 ⟨le_rfl,P.le⟩
  have b : |‖B‖-1|≤d := by
    have ht : π/2∈Icc (0:ℝ) period := ⟨by positivity,by dsimp [period];linarith [pi_pos]⟩
    simpa [ellipse,B] using samples (π/2) ht
  have bnd : |‖(Real.sqrt 2)⁻¹ • (A+B)‖-1|≤d := by
    have ht : π/4∈Icc (0:ℝ) period := ⟨by positivity,by dsimp [period];linarith [pi_pos]⟩
    have r : Real.sqrt 2/2=(Real.sqrt 2)⁻¹ := by
      field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    simpa [ellipse,A,B,Real.cos_pi_div_four,Real.sin_pi_div_four,r,smul_add] using samples (π/4) ht
  obtain ⟨e₁,e₂,h1,h2,ho,aa,bb⟩ := first_frame_of_three_points A B hd hsmall a b bnd
  refine ⟨e₁,e₂,h1,h2,ho,aa,bb,?_⟩
  intro t ht
  have diff : ellipse c t-(cos t • e₁+sin t • e₂)=cos t • (A-e₁)+sin t • (B-e₂) := by
    dsimp [ellipse,A,B];rw [smul_sub,smul_sub];abel
  have e := norm_add_le (cos t • (A-e₁)) (sin t • (B-e₂))
  rw [←diff,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at e
  have ac := mul_le_mul (abs_cos_le_one t) aa (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have bc := mul_le_mul (abs_sin_le_one t) bb (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
  have T := norm_sub_le (c.curve t) (ellipse c t) (cos t • e₁+sin t • e₂)
  linarith only [T,sup t ht,e,ac,bc]

#print axioms round_loop_near_true_circle

#print axioms round_parseval_data
#print axioms round_loop_H1
end
end KiwiLean.S0002.Spectral
