import KiwiLean.S0003.StarTrialAngular
import KiwiLean.S0003.SharpSmoothPlateau
import KiwiLean.S0003.BallTwoCap
/-! Global variational *upper bound* for the original smooth Dirichlet
capacity. A genuine smooth, compact obstacle majorant of known support
is produced at every cutoff; only after this construction do we take the
infimum. No dual characterization or Sobolev regularity is assumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

def starMajorantPrice (μ:Measure H) (β:ℕ) (R:H→ℝ) (g:ℝ):ℝ:=
  ∫e:sphere (0:H) 1, (β:ℝ)/2*((R e.val)^(β:ℝ)+(R e.val)^((β:ℝ)-2)*g^2) ∂μ.toSphere

theorem actual_star_smooth_majorant (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (R:H→ℝ) (rs:ContDiff ℝ ∞ R) (A:Set H)
    {l B g:ℝ} (lp:0<l) (bp':0<B) (range:∀e:H,‖e‖=1→l≤R e ∧ R e≤B)
    (grad:∀e:H,‖e‖=1→‖fderiv ℝ R e‖≤g)
    (dom:∀x∈A,x=0 ∨ ‖x‖≤R (starDirection x)) {a σ:ℝ}
    (ap:0<a) (a1:a<1) (sp:0<σ) (s1:σ<1):
    ∃F:H→ℝ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧
      (∀x, B/a≤‖x‖→F x=0) ∧ (∀x∈A,F x=1) ∧ (∀x,0≤F x ∧ F x≤1) ∧
      (∫x,‖fderiv ℝ F x‖^2 ∂μ)/2 ≤ ((1-σ)⁻¹/(1-a))^2*starMajorantPrice μ β R g:=by
  obtain ⟨χ,cs,left,right,slope,_,χ01⟩:=sharp_smooth_plateau sp s1
  let F:=starTrial R β χ a
  let D:=fderiv ℝ F
  have sm:ContDiff ℝ ∞ F:=starTrial_contDiff a1 lp rs cs (fun e u=>(range e u).1) right
  have bounds (e:H) (u:‖e‖=1):0≤R e ∧ R e≤B:=⟨lp.le.trans (range e u).1,(range e u).2⟩
  have supp:HasCompactSupport F:=starTrial_compact bp ap a1 bp' left bounds
  refine ⟨F,sm,supp,(fun x hx=>starTrial_zero_of_outer bp ap a1 bp' left bounds hx),
    (fun x hx=>starTrial_one a1 right (dom x hx)),?_,?_⟩
  · intro x
    by_cases hz:x=0
    · simp [F,starTrial,hz]
    · simpa only [F,starTrial,ite_eq_right hz] using χ01 ((starTargetRaw R β x-a)/(1-a))
  · have dc:Continuous D:=sm.continuous_fderiv (by simp)
    have cg:HasCompactSupport (fun x:H=>‖D x‖^2):=
      (supp.fderiv (𝕜:=ℝ)).comp_left (g:=fun T:H→L[ℝ]ℝ=>‖T‖^2) (by simp)
    have di:Integrable (fun x:H=>‖D x‖^2) μ:=(dc.norm.pow 2).integrable_of_hasCompactSupport cg
    have read:=actual_angular_disintegration μ (fun x:H=>‖D x‖^2/2) (di.div_const 2)
    let T:=sphere (0:H) 1
    let Bp:=fun e:T=>(β:ℝ)/2*((R e.val)^(β:ℝ)+(R e.val)^((β:ℝ)-2)*g^2)
    have nu (e:T):‖e.val‖=1:=by simpa only [T,Metric.mem_sphere,dist_zero_right] using e.property
    have pos (e:T):0<R e.val:=lp.trans_le (range _ (nu e)).1
    have rc:Continuous (fun e:T=>R e.val):=rs.continuous.comp continuous_subtype_val
    have powc (p:ℝ):Continuous (fun e:T=>(R e.val)^p):=rc.rpow_const (fun e=>Or.inl (pos e).ne')
    have bc:Continuous Bp:=continuous_const.mul ((powc _).add ((powc _).mul continuous_const))
    have bi:Integrable Bp μ.toSphere:=integrableOn_univ.mp
      (bc.continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ)
    rw [←integral_div (2:ℝ),read,show Module.finrank ℝ H-1=β+1 by omega]
    change _≤((1-σ)⁻¹/(1-a))^2*∫e,Bp e ∂μ.toSphere
    rw [←integral_const_mul]
    refine integral_mono_of_nonneg ?_ (bi.const_mul _) ?_
    · apply Eventually.of_forall
      intro e
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      exact mul_nonneg (pow_nonneg hr.out.le _) (div_nonneg (sq_nonneg _) (by norm_num))
    · exact Eventually.of_forall (fun e=>actual_star_ray_price β bp a1 cs rs right slope (nu e) (pos e) (grad _ (nu e)))

theorem actual_star_capacity_upper (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H=β+2) (R:H→ℝ) (rs:ContDiff ℝ ∞ R) (A:Set H)
    {l B g:ℝ} (lp:0<l) (Bp:0<B) (range:∀e:H,‖e‖=1→l≤R e ∧ R e≤B)
    (grad:∀e:H,‖e‖=1→‖fderiv ℝ R e‖≤g)
    (dom:∀x∈A,x=0 ∨ ‖x‖≤R (starDirection x)):
    smoothCapacity μ A≤starMajorantPrice μ β R g:=by
  let P:=starMajorantPrice μ β R g
  let h:=fun t:ℝ=>((1-t)⁻¹/(1-t))^2*P
  have c:ContinuousAt h 0:=by dsimp only [h];fun_prop (disch:=norm_num)
  have limit:Tendsto h (𝓝[>]0) (𝓝 P):=by
    have eq:h 0=P:=by dsimp only [h];norm_num
    exact eq ▸ c.continuousWithinAt
  have l: BddBelow (smoothEnergySet μ A):=by
    refine ⟨0,?_⟩
    rintro u ⟨F,_,_,_,rfl⟩
    exact div_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (by norm_num)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  filter_upwards [self_mem_nhdsWithin,Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (Iio_mem_nhds (zero_lt_one:0<(1:ℝ)))] with t tp t1
  obtain ⟨F,sm,comp,_,inside,_,cost⟩:=actual_star_smooth_majorant μ β bp dim R rs A lp Bp range grad dom tp t1 tp t1
  exact (csInf_le l (show (∫x,‖fderiv ℝ F x‖^2 ∂μ)/2∈smoothEnergySet μ A from
    ⟨F,sm,comp,(fun x hx=>(inside x hx).ge),rfl⟩)).trans cost

#print axioms actual_star_smooth_majorant
#print axioms actual_star_capacity_upper
end KiwiLean.S0003
