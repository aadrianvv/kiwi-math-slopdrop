import KiwiLean.R007.ExactMarkedChargeLink
import KiwiLean.R007.ExactPhysicalChargeCharacteristic
/-! Fourier inversion of one partition size probes two independent
late wings at the same frequency.  This identity is in the *unconditioned*
product law: their dependence after fixing their joint area is retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open KiwiLean.R404 (latticePhase norm_latticePhase)
open scoped ENNReal Topology Interval

theorem phase_plus (a b:ℝ):phase (a+b)=phase a*phase b:=by simp [phase,add_mul,Complex.exp_add]
theorem lattice_plus (θ:ℝ)(a b:ℕ):latticePhase θ (a+b)=latticePhase θ a*latticePhase θ b:=by
  unfold latticePhase;rw[←Complex.exp_add];congr 1;push_cast;ring

theorem product_lattice_integrand {Ω Ψ:Type*}[MeasurableSpace Ω][MeasurableSpace Ψ](μ:Measure Ω)(ν:Measure Ψ)
    [SFinite μ][SFinite ν](Q:Ω→ℕ)(R:Ψ→ℕ)(F:Ω→ℂ)(G:Ψ→ℂ)(n m:ℕ)(t:ℝ):
    mixedIntegrand (μ.prod ν) (fun z=>Q z.1+R z.2) (fun z=>F z.1*G z.2) (n+m) t=
      mixedIntegrand μ Q F n t*mixedIntegrand ν R G m t:=by
  unfold mixedIntegrand;rw[←integral_prod_mul];apply integral_congr_ae;apply ae_of_all;intro z
  simp only [lattice_plus];ring

def combinedArea {w:ℕ}(b:ℕ)(z:(Fin w→ℕ)×(Fin w→ℕ)):ℕ:=blockCharge b z.1+blockCharge b z.2

def combinedMark {w:ℕ}(p:Fin w→unitInterval)(f g:Fin w→ℝ)(z:(Fin w→ℕ)×(Fin w→ℕ)):ℂ:=
  phase (centeredStatistic p f z.1+centeredStatistic p g z.2)

theorem combined_mixed {w:ℕ}(b n:ℕ)(p:Fin w→unitInterval)(f g:Fin w→ℝ)(t:ℝ):
    mixedIntegrand ((blockLaw p).prod (blockLaw p)) (combinedArea b) (combinedMark p f g) n t=
      phase (t*(2*chargeMean b p-(n:ℝ)))*
      ((∫z,phase (centeredStatistic p (fun i=>f i+t*((b:ℝ)+i.val)) z) ∂blockLaw p)*
      (∫z,phase (centeredStatistic p (fun i=>g i+t*((b:ℝ)+i.val)) z) ∂blockLaw p)):=by
  have K:=product_lattice_integrand (blockLaw p) (blockLaw p) (blockCharge b) (blockCharge b)
    (fun z=>phase (centeredStatistic p f z)) (fun z=>phase (centeredStatistic p g z)) n 0 t
  simp only [Nat.add_zero,centered_charge_link,Nat.cast_zero,sub_zero] at K
  have E:combinedMark p f g=fun z=>phase (centeredStatistic p f z.1)*phase (centeredStatistic p g z.2):=by
    funext z;exact phase_plus _ _
  unfold combinedArea
  rw [E,K]
  rw[show t*(2*chargeMean b p-(n:ℝ))=t*(chargeMean b p-(n:ℝ))+t*chargeMean b p by ring,phase_plus];ring

theorem combined_envelope (N b n:ℕ)(np:1≤N)(p:Fin (2*N)→unitInterval)(hp:∀i,p i≠0)
    {ρ:ℝ}(rp:0≤ρ)(floor:∀i,ρ≤1-(p i:ℝ))(f g:Fin (2*N)→ℝ)(θ:ℝ)(ny:|θ|≤Real.pi):
    ‖mixedIntegrand ((blockLaw p).prod (blockLaw p)) (combinedArea b) (combinedMark p f g) n θ‖
      ≤exp ((ρ/8)*(∑i,f i^2)-(ρ*(N:ℝ)/64)*min 1 (((N:ℝ)*|θ|/2)^2)):=by
  have K:=product_lattice_integrand (blockLaw p) (blockLaw p) (blockCharge b) (blockCharge b)
    (fun z=>phase (centeredStatistic p f z)) (fun z=>phase (centeredStatistic p g z)) n 0 θ
  have E:combinedMark p f g=fun z=>phase (centeredStatistic p f z.1)*phase (centeredStatistic p g z.2):=funext fun z=>phase_plus _ _
  rw[Nat.add_zero] at K;unfold combinedArea;rw[E,K,norm_mul]
  have G:=mix_mark_bound (blockLaw p) (blockCharge b) (fun z=>phase (centeredStatistic p g z)) 0 1 (fun _=>(norm_phase _).le) θ
  exact (mul_le_of_le_one_right (norm_nonneg _) G).trans (actual_marked_envelope _ _ _ np p hp rp floor f θ ny)

theorem tilted_load {w:ℕ}(M:ℝ)(L:ℕ)(f:ℝ→ℝ)(t:ℝ)(i:Fin w):
    scalarRecord M L f i+t/(M*sqrt M)*(((L+1:ℕ):ℝ)+i.val)=
    scalarRecord M L (fun x=>f x+t*x) i:=by unfold scalarRecord knot;push_cast;ring

theorem combined_horizon_point {a b ξ:ℝ}(ap:0<a)(M:ℕ→ℝ)(P:∀n,0<M n)(large:Tendsto M atTop atTop)
    (L w n:ℕ→ℕ)(left:Tendsto (fun k=>knot (M k) (L k) 0) atTop (𝓝 a))
    (right:Tendsto (fun k=>knot (M k) (L k) (w k)) atTop (𝓝 b))(ab:a≤b)
    (f g:ℝ→ℝ)(fc:Continuous f)(gc:Continuous g)(t:ℝ)
    (target:Tendsto (fun k=>(2*chargeMean (L k+1) (@rawRates (w k) (M k) (P k) (L k))-(n k:ℝ))/(M k*sqrt (M k))) atTop (𝓝 ξ)):
    let p:=fun k=>@rawRates (w k) (M k) (P k) (L k)
    Tendsto (fun k=>mixedIntegrand ((blockLaw (p k)).prod (blockLaw (p k))) (combinedArea (L k+1))
        (combinedMark (p k) (scalarRecord (M k) (L k) f) (scalarRecord (M k) (L k) g)) (n k) (t/(M k*sqrt (M k)))) atTop
      (𝓝 (phase (ξ*t)*((exp (-(∫x in a..b,(f x+t*x)^2*wingDensity x)/2):ℂ)*
                     (exp (-(∫x in a..b,(g x+t*x)^2*wingDensity x)/2):ℂ)))):=by
  intro p
  have A:=scalar_late_char ap M P large L w left right ab (fun x=>f x+t*x) (fc.add (continuous_const.mul continuous_id))
  have B:=scalar_late_char ap M P large L w left right ab (fun x=>g x+t*x) (gc.add (continuous_const.mul continuous_id))
  have C:Continuous phase:=by unfold phase;fun_prop
  have h:=(C.continuousAt.tendsto.comp (target.mul_const t)).mul (A.mul B)
  apply h.congr;intro k
  rw[combined_mixed];simp_rw [tilted_load]
  apply congrArg (fun c:ℂ=>c*_)
  apply congrArg phase
  ring

#print axioms combined_horizon_point
#print axioms combined_envelope
end KiwiLean.R007.BlockFourier.MacroBridge
