# S0002 equality companion, source-only continuation

These two modules are work in progress, not strict verified proofs. NegativeRDirection real quartic and third harmonic were independently strict; the trial energy algebra is repaired but pending recompilation.

## KiwiLean/S0002/NegativeRDirection.lean
```lean
import KiwiLean.S0002.PerturbationPolynomial
import KiwiLean.S0002.FiniteVariation
import Mathlib.Data.Fin.VecNotation

/-! Opposite direction for the non-Euclidean equality companion: in the
actual plane x+y+z=0 the quartic is constant, and its normal derivative is
one pure third harmonic. The explicit optimal normal gives −2π. -/
namespace KiwiLean.S0002.NegativeRDirection
noncomputable section
open Real Perturbation Jacobi
abbrev Vec := V ℝ
def ea : ℝ := sqrt 2/2
def eb : ℝ := sqrt 6/6
def en : ℝ := sqrt 3/3
def base (θ : ℝ) : Vec := ![ea*cos θ+eb*sin θ,-ea*cos θ+eb*sin θ,-2*eb*sin θ]
def normal : Vec := ![en,en,en]
def quartic (x : Vec) : ℝ := rIn (1/2) x
private lemma squares : ea^2=1/2 ∧ eb^2=1/6 ∧ en^2=1/3 := by
  norm_num [ea,eb,en,div_pow,Real.sq_sqrt]
private theorem coeffTriple : 6*en*eb=sqrt 2 := by
  have pos : 0≤6*en*eb := by dsimp [en,eb];positivity
  have R : (6*en*eb)^2=2 := by rw [mul_pow,mul_pow,squares.2.2,squares.2.1];norm_num
  rw [←Real.sqrt_sq pos,R]

theorem base_equator (θ : ℝ) : base θ 0 + base θ 1 + base θ 2=0 ∧
    (base θ 0)^2+(base θ 1)^2+(base θ 2)^2=1 := by
  have tr := sin_sq_add_cos_sq θ
  dsimp [base]
  constructor
  · ring
  · calc
      _ = 2*ea^2*cos θ^2+6*eb^2*sin θ^2 := by ring
      _=1 := by rw [squares.1,squares.2.1];linarith

theorem actual_quartic (θ : ℝ) : quartic (base θ)=1/4 := by
  obtain ⟨hz,hu⟩:=base_equator θ
  let x:=base θ 0;let y:=base θ 1;let z:=base θ 2
  change (1/2:ℝ)*(3*(x^4+y^4+z^4)-1)=1/4
  change x+y+z=0 at hz;change x^2+y^2+z^2=1 at hu
  have Z : z= -x-y := by linarith
  have eq : 2*(x^4+y^4+z^4)=(x^2+y^2+z^2)^2 := by rw [Z];ring
  rw [hu] at eq;linarith

private theorem actual_rderiv (x n : Vec) : fderiv ℝ quartic x n = drIn (1/2) x n := by
  let u (a : ℝ) : Vec := fun i ↦ x i+a*n i
  have ui (i) : HasDerivAt (fun a : ℝ ↦ u a i) (n i) 0 := by
    simpa [u] using (hasDerivAt_id (0:ℝ)).mul_const (n i) |>.const_add (x i)
  have du := hasDerivAt_pi.mpr ui
  have u0 : u 0=x := by ext i; simp [u]
  have A := ((((ui 0).pow 4).add ((ui 1).pow 4)).add ((ui 2).pow 4)).const_mul 3
  have B := (A.sub_const 1).const_mul (1/2:ℝ)
  have F : Differentiable ℝ quartic := by unfold quartic rIn; fun_prop
  have K := (F (u 0)).hasFDerivAt.comp_hasDerivAt 0 du
  have r : HasDerivAt (quartic ∘ u) (drIn (1/2) x n) 0 := by
    convert B using 1 <;> first | rfl | (dsimp [drIn,u]; ring)
  rw [u0] at K; exact K.unique r

theorem actual_normal_third_mode (θ : ℝ) :
    fderiv ℝ quartic (base θ) normal = sqrt 2 * sin (3*θ) := by
  rw [actual_rderiv,Real.sin_three_mul]
  let c:=cos θ;let s:=sin θ
  have sc : c^2=1-s^2 := by dsimp [c,s];linarith [sin_sq_add_cos_sq θ]
  dsimp [drIn,base,normal]
  change _=sqrt 2*(3*s-4*s^3)
  calc
    _ = 36*en*eb*(ea^2*c^2*s-eb^2*s^3) := by dsimp [c,s];ring
    _ = (6*en*eb)*(3*s-4*s^3) := by rw [squares.1,squares.2.1,sc];ring
    _ = _ := by rw [coeffTriple]

theorem trial_value : functional {3} (fun _ ↦ (0,0)) (fun _ ↦ (0,sqrt 2))
      (fun _ ↦ (0,-sqrt 2/2)) = -2*π := by
  rw [functional_exact _ (by simp)]
  norm_num [energy,oddEnergy,kinetic,force,rotate,derivative,add,dot,normSq]
  rw [show -(2*π)=π*(-2) by ring]
  congr 1
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

#print axioms actual_quartic
#print axioms actual_normal_third_mode
#print axioms trial_value
end
end KiwiLean.S0002.NegativeRDirection

```

## KiwiLean/S0002/PathSpeedContinuity.lean
```lean
import KiwiLean.S0002.UniformRelative
import KiwiLean.S0002.RadialPullback
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Relative comparison of physical lengths along the same round-speed
paths as the radial shape varies along a smooth affine interpolation. -/
namespace KiwiLean.S0002.GirthContinuity
open Real Set Filter MeasureTheory NormedSpace Pullback
open scoped Topology ContDiff InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def blend (F G : E → ℝ) (s : ℝ) (x : E) := (1-s)*F x+s*G x

theorem blend_smooth (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (s : ℝ) :
  ContDiff ℝ 1 (blend F G s) := (contDiff_const.mul hF).add (contDiff_const.mul hG)

def blendDerivative (F G : E → ℝ) (s : ℝ) (u z : E) := (1-s)*fderiv ℝ F u z+s*fderiv ℝ G u z

theorem blend_deriv (F G : E → ℝ) (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (s : ℝ) (u z : E) :
    fderiv ℝ (blend F G s) u z=blendDerivative F G s u z := by
  have d := (((hF u).hasFDerivAt.const_mul (1-s)).add ((hG u).hasFDerivAt.const_mul s)).fderiv
  change (fderiv ℝ (blend F G s) u) z=_
  rw [d]; rfl

def density (F G : E → ℝ) (ε : ℝ) (p : ℝ × (E × E)) :=
    unitSpeedFactor (blend F G p.1) p.2.1 p.2.2 (blendDerivative F G p.1 p.2.1 p.2.2) ε

theorem density_pos (F G : E → ℝ) (ε : ℝ) (p : ℝ × (E × E)) : 0 < density F G ε p := by
  unfold density unitSpeedFactor denominator
  positivity

theorem density_continuous (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (ε : ℝ) :
    Continuous (density F G ε) := by
  have f' : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  have g' : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by simp)
  have d : Continuous (fun p : ℝ × (E × E) ↦ blendDerivative F G p.1 p.2.1 p.2.2) := by
    unfold blendDerivative
    fun_prop
  have den : Continuous (fun p : ℝ × (E × E) ↦ denominator (blendDerivative F G p.1 p.2.1 p.2.2) ε) := by
    unfold denominator; fun_prop
  have dn (p : ℝ × (E × E)) : denominator (blendDerivative F G p.1 p.2.1 p.2.2) ε ≠ 0 := by
    unfold denominator; positivity
  have sh : Continuous (fun p : ℝ × (E × E) ↦ shiftedDirection p.2.1 p.2.2 (blendDerivative F G p.1 p.2.1 p.2.2) ε) := by
    unfold shiftedDirection
    exact (den.inv₀ dn).smul (by fun_prop)
  have cf := hF.continuous
  have cg := hG.continuous
  unfold density unitSpeedFactor blend
  fun_prop

def tangentData (c : RoundSpeedLoop E) (t : ℝ) : E × E :=
  (c.curve t,normalize (deriv c.curve t))

theorem tangent_ae (c : RoundSpeedLoop E) : ∀ᵐ t ∂volume.restrict (Ioc 0 (2*π)),
    tangentData c t ∈ sphere (0:E) 1 ×ˢ sphere (0:E) 1 := by
  filter_upwards [c.speed_ae] with t ht
  have hn : deriv c.curve t ≠ 0 := by intro h; rw [h,norm_zero] at ht; exact c.pos.ne ht
  exact ⟨by simpa [tangentData,mem_sphere,dist_zero_right] using c.unit t,
    by simpa [tangentData,mem_sphere,dist_zero_right] using norm_normalize hn⟩


private theorem tangent_meas (c : RoundSpeedLoop E) :
    AEStronglyMeasurable (tangentData c) (volume.restrict (Ioc 0 (2*π))) := by
  have co : ContinuousOn c.curve (Ioc 0 (2*π)) := c.ac.continuousOn.mono (by
    rw [uIcc_of_le (by positivity : 0 ≤ 2*π)]; exact Ioc_subset_Icc_self)
  have cm := co.aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have dd : StronglyMeasurable (deriv c.curve) := stronglyMeasurable_deriv c.curve
  have dm : StronglyMeasurable (fun t ↦ normalize (deriv c.curve t)) := by
    unfold normalize; borelize E; exact (dd.norm.measurable.inv.smul dd.measurable).stronglyMeasurable
  exact cm.prodMk dm.aestronglyMeasurable

private theorem density_integrable (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s : ℝ) (c : RoundSpeedLoop E) :
    Integrable (fun t ↦ density F G ε (s,tangentData c t)) (volume.restrict (Ioc 0 (2*π))) := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have hc : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let D := fun x : E × E ↦ density F G ε (s,x)
  have cd : Continuous D := (density_continuous F G hF hG ε).comp (continuous_const.prodMk continuous_id)
  obtain ⟨B,hB⟩ := hc.bddAbove_image cd.continuousOn
  apply (integrable_const B).mono' (cd.comp_aestronglyMeasurable (tangent_meas c))
  filter_upwards [tangent_ae c] with t ht
  rw [Real.norm_eq_abs,abs_of_pos (density_pos F G ε _)]
  exact hB ⟨tangentData c t,ht,rfl⟩

private theorem actual_length (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s : ℝ) (c : RoundSpeedLoop E) :
    inducedLength (blend F G s) ε c=c.speed*∫ t in (0:ℝ)..2*π,density F G ε (s,tangentData c t) := by
  rw [inducedLength_eq _ ((blend_smooth F G hF hG s).differentiable (by decide))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  unfold density tangentData
  rw [blend_deriv F G (hF.differentiable (by decide)) (hG.differentiable (by decide))]

/-- Uniform two-sided comparison holds for every round-speed loop, with
no bound on the length or on the number of segments. -/
theorem length_relative (F G : E → ℝ) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (ε s e : ℝ) (he : 0<e) : ∀ᶠ t in 𝓝 s, ∀ c : RoundSpeedLoop E,
    (1-e)*inducedLength (blend F G s) ε c ≤ inducedLength (blend F G t) ε c ∧
    inducedLength (blend F G t) ε c ≤ (1+e)*inducedLength (blend F G s) ε c := by
  let K := sphere (0:E) 1 ×ˢ sphere (0:E) 1
  have H := uniform_relative (density F G ε) K ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
    (density_continuous F G hF hG ε) s (fun x _ => density_pos F G ε _) e he
  filter_upwards [H] with t ht
  intro c
  have intS := density_integrable F G hF hG ε s c
  have intT := density_integrable F G hF hG ε t c
  rw [actual_length F G hF hG ε s c,actual_length F G hF hG ε t c]
  simp only [intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
  have l : ∀ᵐ x ∂volume.restrict (Ioc 0 (2*π)),
      (1-e)*density F G ε (s,tangentData c x) ≤ density F G ε (t,tangentData c x) := by
    filter_upwards [tangent_ae c] with x hx; exact (ht _ hx).1
  have u : ∀ᵐ x ∂volume.restrict (Ioc 0 (2*π)),
      density F G ε (t,tangentData c x) ≤ (1+e)*density F G ε (s,tangentData c x) := by
    filter_upwards [tangent_ae c] with x hx; exact (ht _ hx).2
  have L := integral_mono_ae (intS.const_mul (1-e)) intT l
  have U := integral_mono_ae intT (intS.const_mul (1+e)) u
  rw [integral_const_mul] at L U
  constructor
  · calc _ = c.speed*((1-e)*(∫ x in Ioc 0 (2*π),density F G ε (s,tangentData c x))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left L c.pos.le
  · calc _ ≤ c.speed*((1+e)*(∫ x in Ioc 0 (2*π),density F G ε (s,tangentData c x))) := mul_le_mul_of_nonneg_left U c.pos.le
         _ = _ := by ring

/-- Continuity of the unrestricted infimum of physical integral lengths. -/
theorem continuous_blended_infimum [Nonempty (RoundSpeedLoop E)] (F G : E → ℝ)
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (ε : ℝ) :
    Continuous (fun s : ℝ ↦ value (inducedLength (blend F G s) ε)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply continuousAt_value
  · intro t c
    rw [actual_length F G hF hG ε t c,intervalIntegral.integral_of_le (by positivity : (0:ℝ)≤2*π)]
    exact mul_nonneg c.pos.le (integral_nonneg (fun _ => (density_pos F G ε _).le))
  · intro e he; exact length_relative F G hF hG ε s e he

end
end KiwiLean.S0002.GirthContinuity

```

## KiwiLean/S0002/TrialGeometry.lean
```lean
import KiwiLean.S0002.EuclideanOrbit
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

/-! A literal antiperiodic normal graph over a round great circle. Its
round speed is computed exactly, rather than assuming a graph jet. -/
namespace KiwiLean.S0002.PhysicalFourier
open Real NormedSpace
open scoped InnerProductSpace
noncomputable section

def trialDen (h ε : ℝ) := Real.sqrt (1+(ε*h)^2)
def trialPoint (b n : E) (h ε : ℝ) := (trialDen h ε)⁻¹ • (b+(ε*h) • n)
def trialVel (b v n : E) (h k ε : ℝ) := (trialDen h ε)⁻¹ • v +
  ((ε*k)/(trialDen h ε)^3) • n - ((ε^2*h*k)/(trialDen h ε)^3) • b

theorem trialDen_pos (h ε : ℝ) : 0 < trialDen h ε := by unfold trialDen; positivity

theorem trialDen_sq (h ε : ℝ) : trialDen h ε ^ 2 = 1+(ε*h)^2 := by unfold trialDen; rw [Real.sq_sqrt (by positivity)]

theorem trial_unit (b n : E) (hb : ‖b‖=1) (hn : ‖n‖=1) (hbn : ⟪b,n⟫_ℝ=0) (h ε : ℝ) :
  ‖trialPoint b n h ε‖=1 := by
  have H : ‖b+(ε*h) • n‖^2=1+(ε*h)^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,hbn,norm_smul,Real.norm_eq_abs,hb,hn,mul_zero,mul_one,sq_abs];ring
  have N : ‖b+(ε*h) • n‖=trialDen h ε := by
    unfold trialDen; rw [←H,Real.sqrt_sq (norm_nonneg _)]
  rw [trialPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (trialDen_pos h ε)),N,inv_mul_cancel₀ (trialDen_pos h ε).ne']

theorem trial_velocity (b : ℝ→E) (h : ℝ→ℝ) (n : E) (ε t : ℝ) (v : E) (k : ℝ)
    (hb : HasDerivAt b v t) (hh : HasDerivAt h k t) :
    HasDerivAt (fun x ↦ trialPoint (b x) n (h x) ε) (trialVel (b t) v n (h t) k ε) t := by
  have d0 := (((hh.const_mul ε).pow 2).const_add 1).sqrt (by positivity : 1 + (ε * h t)^2 ≠ 0)
  have d : HasDerivAt (fun x ↦ trialDen (h x) ε) (ε^2*h t*k/trialDen (h t) ε) t := by
    convert d0 using 1
    · funext x; rfl
    · dsimp [trialDen]; field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0<1+(ε*h t)^2)]; ring
  have H := (d.inv (trialDen_pos _ _).ne').smul (hb.add ((hh.const_mul ε).smul_const n))
  convert H using 1
  · unfold trialPoint; rfl
  · unfold trialVel
    have nz := (trialDen_pos (h t) ε).ne'
    have ds := trialDen_sq (h t) ε
    module

theorem trial_speed_sq (b v n : E) (hb : ‖b‖=1) (hv : ‖v‖=1) (hn : ‖n‖=1)
    (hbv : ⟪b,v⟫_ℝ=0) (hbn : ⟪b,n⟫_ℝ=0) (hvn : ⟪v,n⟫_ℝ=0) (h k ε : ℝ) :
    ‖trialVel b v n h k ε‖^2 = (1+(ε*h)^2+(ε*k)^2)/(1+(ε*h)^2)^2 := by
  let d := trialDen h ε
  have d2 : d^2=1+(ε*h)^2 := trialDen_sq h ε
  have nz : d≠0 := (trialDen_pos h ε).ne'
  have O1 : ⟪v,b⟫_ℝ=0 := by rw [real_inner_comm,hbv]
  have O2 : ⟪n,b⟫_ℝ=0 := by rw [real_inner_comm,hbn]
  unfold trialVel
  change ‖d⁻¹ • v + ((ε*k)/d^3) • n - ((ε^2*h*k)/d^3) • b‖^2=_
  rw [norm_sub_sq_real,norm_add_sq_real,real_inner_add_left]
  simp only [real_inner_smul_left,real_inner_smul_right,hvn,O1,O2,mul_zero,add_zero,sub_zero,
    norm_smul,Real.norm_eq_abs,hb,hv,hn,mul_one,sq_abs]
  field_simp [nz, show 1+(ε*h)^2≠0 by positivity]
  nlinarith only [d2, congrArg (fun x:ℝ=>x^2) d2, congrArg (fun x:ℝ=>x^3) d2]

end
end KiwiLean.S0002.PhysicalFourier

```
