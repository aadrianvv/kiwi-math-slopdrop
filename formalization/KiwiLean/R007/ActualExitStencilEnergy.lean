import KiwiLean.R007.ExitStencilCensus
/-! Genuine finite macroscopic Gaussian cut-stencil, on its true physical
observation cells. Its normalized kernels converge in squared white energy,
not just at the selected pointwise cuts. A varying positive modal temperature,
arbitrary cut sequences and chopped terminal windows are allowed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal Topology

theorem finite_stencil_energy {ε x theta:ℝ}(ep:0<ε)(lp:0<theta)(reserve:Bool)
    {N:ℕ→ℕ}(nl:Tendsto N atTop atTop){a β:ℕ→ℝ}
    (la:Tendsto a atTop (𝓝 theta))(lb:Tendsto β atTop (𝓝 x)):
    let f:=fun n z=>integerExitSeed (N n) ε (fun i=>exitKernel reserve (a n) (β n) ((i:ℝ)/N n)) z
    Tendsto (fun n=>∫z in Ioc ε 1,(f n z-exitKernel reserve theta x z)^2) atTop (𝓝 0):=by
  intro f
  let G:=fun n z=>(f n z-exitKernel reserve theta x z)^2
  have em:Measurable (exitKernel reserve theta x):=by
    cases reserve <;> unfold exitKernel heatClip unitClip exitAmplitude keepGain KiwiLean.R007.BlockFourier.cellSD <;> fun_prop
  have gm(n:ℕ):Measurable (G n):=by
    have H:Measurable (f n):=Finset.measurable_fun_sum _ (fun i _=>(exitCell_meas _ _).const_mul _)
    exact (H.sub em).pow_const _
  have conv:∀ᵐz ∂volume.restrict (Ioc ε 1),Tendsto (fun n=>G n z) atTop (𝓝 0):=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=ε) (b:=1))] with z h
    have zp:=ep.trans h.1
    have kept:=address_eventually_retained zp h.1 h.2 nl
    have v:=moving_exitKernel lp zp reserve la lb (exit_address_limit zp nl)
    have actual:Tendsto (fun n=>f n z) atTop (𝓝 (exitKernel reserve theta x z)):=by
      apply v.congr'
      filter_upwards [nl.eventually_ge_atTop 1,kept] with n pos hn
      dsimp only [f]
      rw [integer_exit_read_at pos ε zp,if_pos hn]
    simpa only [G,sub_self,zero_pow (by decide:2≠0)] using (actual.sub_const (exitKernel reserve theta x z)).pow 2
  have integrable:Integrable (fun _:ℝ=>(4:ℝ)) (volume.restrict (Ioc ε 1)):=integrable_const _
  have dom:∀ᶠ n in atTop,∀ᵐz ∂volume.restrict (Ioc ε 1),‖G n z‖≤(4:ℝ):=by
    filter_upwards [nl.eventually_ge_atTop 1] with n np
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=ε) (b:=1))] with z hz
    have z₀:=ep.trans hz.1
    have H:0≤f n z ∧ f n z≤2:=by
      dsimp only [f]
      rw [integer_exit_read_at np ε z₀];split
      · exact exitKernel_bound .. 
      · norm_num
    have V:=exitKernel_bound reserve theta x z
    change ‖(_-_)^2‖≤(4:ℝ)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num:(0:ℝ)≤2)).mpr
      (abs_le.mpr ⟨by linarith only [H.1,V.2],by linarith only [H.2,V.1]⟩)
  have lim:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioc ε 1)) (l:=atTop)
    (F:=G) (f:=fun _:ℝ=>(0:ℝ)) (fun _:ℝ=>(4:ℝ)) (Eventually.of_forall (fun n=>(gm n).aestronglyMeasurable))
    dom integrable conv
  simpa only [integral_zero] using lim

#print axioms finite_stencil_energy
end KiwiLean.R007.Gaussian
