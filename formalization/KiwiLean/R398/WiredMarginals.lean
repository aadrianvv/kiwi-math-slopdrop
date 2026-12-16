import KiwiLean.R398.CircuitRefresh

/-!
# Marginals of the conditioned coupling after refresh

Writing the conditional observable as a quotient is legitimate because
the unconditioned observable vanishes off the reaching event. The
identity is exact, both for the arm and for the smoothed weight.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory ProbabilityTheory
noncomputable section

def inner (ℓ : ℝ) : Set Site := disk (50*ℓ+1)

def reachProb (U : Set Site) (ℓ : ℝ) : ℝ := (siteLaw critical).real (reach U (100*ℓ))

def condArm (U : Set Site) (ℓ : ℝ) : ℝ := armProb U / reachProb U ℓ

def condSmooth (h : ℝ → ℝ) (U : Set Site) (ℓ : ℝ) : ℝ := smooth h ℓ U / reachProb U ℓ

theorem reachProb_pos {U : Set Site} {ℓ : ℝ} (dom : Domain U) (lp : 1 ≤ ℓ) :
    0 < reachProb U ℓ := reach_pos dom (by linarith : 0 ≤ 100*ℓ)

theorem condArm_pos {U : Set Site} {ℓ : ℝ} (dom : Domain U) (lp : 1 ≤ ℓ) :
    0 < condArm U ℓ := div_pos (arm_pos dom) (reachProb_pos dom lp)

theorem condArm_eq {U : Set Site} {ℓ : ℝ} (dom : Domain U) (lp : 1 ≤ ℓ) :
    (reachLaw U (100*ℓ)).real {ω | BoundaryArm U ω} = condArm U ℓ := by
  have sub := boundary_subset_reach dom.2.1 (by linarith : 0 ≤ 100*ℓ)
  rw [reachLaw,measureReal_def,cond_apply (reach_measurable dom.1 _) _ _,
    inter_eq_self_of_subset_right sub,ENNReal.toReal_mul,ENNReal.toReal_inv,
    condArm,div_eq_mul_inv,mul_comm]
  rfl

theorem Window.condSmooth_eq {h : ℝ → ℝ} (win : Window h) {U : Set Site} {ℓ : ℝ}
    (dom : Domain U) (lp : 1 ≤ ℓ) :
    (∫ ω, sample h ℓ U ω ∂reachLaw U (100*ℓ)) = condSmooth h U ℓ := by
  unfold reachLaw ProbabilityTheory.cond
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ far => win.vanish lp dom.1 far),
    condSmooth,div_eq_mul_inv,mul_comm]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {J : Measure Ω} [IsProbabilityMeasure J]
  {g : Ω → Config} {U : Set Site} {ℓ : ℝ}

def refreshed (ℓ : ℝ) (g : Ω → Config) (p : Ω × Config) : Config := refresh (inner ℓ) (g p.1) p.2

theorem refreshed_marginal (dom : Domain U) (lp : 1 ≤ ℓ)
    (marg : MeasurePreserving g J (reachLaw U (100*ℓ))) :
    MeasurePreserving (refreshed ℓ g) (J.prod (siteLaw critical)) (reachLaw U (100*ℓ)) := by
  have sub : inner ℓ ⊆ disk (100*ℓ-1) := by
    intro x h
    exact (show euclideanRadius x ≤ 50*ℓ+1 from h).trans (by linarith)
  exact (refresh_reach dom.1 sub).comp (marg.prod (MeasurePreserving.id _))

theorem refreshed_arm (dom : Domain U) (lp : 1 ≤ ℓ)
    (marg : MeasurePreserving g J (reachLaw U (100*ℓ))) :
    (J.prod (siteLaw critical)).real {p | BoundaryArm U (refreshed ℓ g p)} = condArm U ℓ := by
  have mp := refreshed_marginal dom lp marg
  exact (mp.measureReal_preimage (boundary_measurable U).nullMeasurableSet).trans
    (condArm_eq dom lp)

theorem Window.refreshed_smooth {h : ℝ → ℝ} (win : Window h) (dom : Domain U)
    (lp : 1 ≤ ℓ) (marg : MeasurePreserving g J (reachLaw U (100*ℓ))) :
    (∫ p, sample h ℓ U (refreshed ℓ g p) ∂J.prod (siteLaw critical)) = condSmooth h U ℓ := by
  have mp := refreshed_marginal dom lp marg
  rw [← integral_map mp.measurable.aemeasurable (sample_measurable h ℓ dom.1).aestronglyMeasurable,
    mp.map_eq,win.condSmooth_eq dom lp]

theorem Window.refreshed_integrable {h : ℝ → ℝ} (win : Window h) (dom : Domain U)
    (lp : 1 ≤ ℓ) (marg : MeasurePreserving g J (reachLaw U (100*ℓ))) :
    Integrable (fun p => sample h ℓ U (refreshed ℓ g p)) (J.prod (siteLaw critical)) := by
  have mp := refreshed_marginal dom lp marg
  apply Integrable.mono' (integrable_const (1:ℝ))
    ((sample_measurable h ℓ dom.1).comp mp.measurable).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (win.sample_bounds ℓ U _).1]
  exact (win.sample_bounds ℓ U _).2

end
end KiwiLean.R398.Arm
