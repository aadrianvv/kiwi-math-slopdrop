import KiwiLean.R007.PositivePacketLogGram
import KiwiLean.R007.WhiteShiftSupport
/-! Passage from unit-scale macroscopic kernels to a *fixed* right cap in
the observed logarithmic sheet. It provides exact joint placement and
energy, not just convergence in law of an unrelated standard white noise. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace

def scaleExit (T:ℝ)(f:ℝ→ℝ)(x:ℝ):ℝ:=exp (-T/2)*f (x*exp (-T))

theorem log_pull_exit_translation (T:ℝ)(f:ℝ→ℝ)(s:ℝ):
    logPull (scaleExit T f) s=logPull f (s-T):=by
  simp only [scaleExit,logPull,←mul_assoc,←exp_add]
  rw [show s/2+ -T/2=(s-T)/2 by ring,show s+ -T=s-T by ring]

theorem white_shift_composition (a b:ℝ)(u:Driving):
    whiteShift a (whiteShift b u)=whiteShift (a+b) u:=by
  let f:=fun x:ℝ=>x+-a
  let g:=fun x:ℝ=>x+-b
  let z:=fun x:ℝ=>x+-(a+b)
  have F:MeasurePreserving f volume volume:=measurePreserving_add_right volume (-a)
  have G:MeasurePreserving g volume volume:=measurePreserving_add_right volume (-b)
  have Z:MeasurePreserving z volume volume:=measurePreserving_add_right volume (-(a+b))
  have A:⇑(whiteShift a (whiteShift b u))=ᵐ[volume](whiteShift b u) ∘ f:=Lp.coeFn_compMeasurePreserving _ F
  have B:⇑(whiteShift b u)=ᵐ[volume]u ∘ g:=Lp.coeFn_compMeasurePreserving _ G
  have C:⇑(whiteShift (a+b) u)=ᵐ[volume]u ∘ z:=Lp.coeFn_compMeasurePreserving _ Z
  apply Lp.ext
  filter_upwards [A,F.quasiMeasurePreserving.ae_eq_comp B,C] with x a₀ b₀ c₀
  rw [a₀,b₀,c₀]
  change u ((x+ -a)+ -b)=u (x+ -(a+b))
  congr 1;ring

theorem scaled_right_cap_readout {f:ℝ→ℝ}(me:Measurable f)(hp:MemLp f 2 volume)(R T:ℝ)
    (F:MemLp (scaleExit T f) 2 volume):
    let m:Measurable (scaleExit T f):=measurable_const.mul (me.comp (measurable_id.mul_const _))
    let u:Driving:=(positive_pull_mem me hp).toLp (logPull f)
    (positive_pull_mem m F).toLp (logPull (scaleExit T f))=whiteShift (T-R) (whiteShift R u):=by
  intro m u
  rw [white_shift_composition,sub_add_cancel]
  let g:=fun x:ℝ=>x+-T
  have G:MeasurePreserving g volume volume:=measurePreserving_add_right volume (-T)
  have eq:⇑(whiteShift T u)=ᵐ[volume]u ∘ g:=Lp.coeFn_compMeasurePreserving _ G
  have eu:⇑u=ᵐ[volume]logPull f:=(positive_pull_mem me hp).coeFn_toLp
  apply Lp.ext
  filter_upwards [(positive_pull_mem m F).coeFn_toLp,eq,G.quasiMeasurePreserving.ae_eq_comp eu] with x a b c
  rw [a,b,c,log_pull_exit_translation]
  rfl

theorem compact_exit_cap_supported {f:ℝ→ℝ}(me:Measurable f)(hp:MemLp f 2 volume)(R:ℝ)
    (sf:∀x∉Ioc (exp (-R)) 1,f x=0):
    sheetSupported (Ioc 0 R) (whiteShift R ((positive_pull_mem me hp).toLp (logPull f))):=by
  have U:sheetSupported (Ioc (-R) 0) ((positive_pull_mem me hp).toLp (logPull f)):=by
    filter_upwards [(positive_pull_mem me hp).coeFn_toLp] with s h ns
    rw [h,logPull,sf _ (fun x=>ns ⟨exp_lt_exp.mp x.1,by simpa only [←exp_zero,exp_le_exp] using x.2⟩),mul_zero]
  simpa only [add_neg_cancel,add_zero] using white_shift_supported U R

theorem compact_exit_cap_energy {f:ℝ→ℝ}(me:Measurable f)(hp:MemLp f 2 volume)(R:ℝ)
    (sf:∀x∉Ioi 0,f x=0):
    ‖whiteShift R ((positive_pull_mem me hp).toLp (logPull f))‖^2=∫x,(f x)^2:=by
  rw [(whiteShift R).norm_map,←real_inner_self_eq_norm_sq,←positive_pull_gram me me hp hp sf,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hp.coeFn_toLp] with x e
  rw [Real.inner_apply,e,sq]
#print axioms scaled_right_cap_readout
#print axioms compact_exit_cap_supported
#print axioms compact_exit_cap_energy
end KiwiLean.R007.Gaussian
