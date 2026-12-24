import KiwiLean.R007.PolynomialAreaMass
import KiwiLean.R007.ModeWindowDeficit
/-! Genuine all-integer conjugate-to-graphical barrier transfer.
On even sizes, conditional on being dominated by one's conjugate,
the probability that the uniform partition is graphical tends to one.
No persistence exponent or prefactor is assumed for this statement. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real
open scoped ENNReal Topology

def graphMass (n:ℕ):ℝ:=(boltzLaw (liveTilt n)).real (allCuts n id)
theorem graphMass_le (n:ℕ):graphMass n≤baseMass n:=by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro u ⟨H,K⟩
  refine ⟨H,fun k h=>?_⟩
  have E:=K k h
  change cappedMass k u.counts.1+k≤cappedMass k u.counts.2 at E
  change cappedMass k u.counts.1+0≤_
  omega

def winError (e:ℝ) (m:ℕ):ℝ:=2*tailRoot^(m-1)/(1-tailRoot)+
  ((3*m+1:ℕ):ℝ)*34*Real.exp (-(e^2)*(m:ℝ)/2)

theorem weighted_window_error {e:ℝ} (he:0<e):
    Tendsto (fun n=>(liveHalf n:ℝ)^7*winError e (liveHalf n)) atTop (𝓝 0):=by
  let r:=Real.exp (-(e^2)/2)
  have r0:0<r:=Real.exp_pos _
  have r1:r<1:=Real.exp_lt_one_iff.mpr (by nlinarith only [sq_pos_of_pos he])
  have A:=tendsto_pow_const_mul_const_pow_of_lt_one 7 tailRoot_pos.le tailRoot_lt_one
  have B:=tendsto_pow_const_mul_const_pow_of_lt_one 8 r0.le r1
  have C:=tendsto_pow_const_mul_const_pow_of_lt_one 7 r0.le r1
  have D:=((A.const_mul (2/(tailRoot*(1-tailRoot)))).add (B.const_mul 102)).add (C.const_mul 34)
  simp only [mul_zero,add_zero] at D
  apply (D.comp liveHalf_tendsto).congr'
  filter_upwards with n
  let m:=liveHalf n
  have P:0<m:=liveHalf_pos n
  have X:tailRoot^(m-1)*tailRoot=tailRoot^m:=by rw [←pow_succ,show m-1+1=m by omega]
  have Y:r^m=Real.exp (-(e^2)*(m:ℝ)/2):=by dsimp [r];rw [←Real.exp_nat_mul];congr 1;ring
  change 2/(tailRoot*(1-tailRoot))*((m:ℝ)^7*tailRoot^m)+102*((m:ℝ)^8*r^m)+34*((m:ℝ)^7*r^m)=
    (m:ℝ)^7*winError e m
  unfold winError
  rw [←X,Y]
  push_cast
  field_simp [tailRoot_pos.ne',(sub_pos.mpr tailRoot_lt_one).ne']
  ring

theorem all_shifted_price_ratio :
    Tendsto (fun n=>graphMass n/baseMass n) atTop (𝓝 1) := by
  obtain ⟨c,cp,lower⟩:=actual_area_conjugate_poly
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let e:=min (ε/192) (1/64)
  have e0:0<e:=lt_min (by positivity) (by norm_num)
  have es:e≤1/32:=(min_le_right _ _).trans (by norm_num)
  have ep:e≤ε/192:=min_le_left _ _
  have large:∀ᶠ n:ℕ in atTop,1≤e*(liveHalf n:ℝ):=by
    have H:=((tendsto_natCast_atTop_atTop (R:=ℝ)).comp liveHalf_tendsto).eventually_ge_atTop (1/e)
    filter_upwards [H] with n hn
    change 1/e≤(liveHalf n:ℝ) at hn
    simpa only [mul_comm e] using (div_le_iff₀ e0).mp hn
  have small:∀ᶠ n:ℕ in atTop,(liveHalf n:ℝ)^7*winError e (liveHalf n)<ε*c/3:=
    (weighted_window_error e0).eventually (gt_mem_nhds (by positivity))
  filter_upwards [lower,large,small] with n hn hl hs
  let m:=liveHalf n
  let C:=baseMass n;let G:=graphMass n
  have mp:0<(m:ℝ):=by exact_mod_cast liveHalf_pos n
  have m7:0<(m:ℝ)^7:=pow_pos mp _
  have c0:0<C:=pos_of_mul_pos_right (cp.trans_le hn) m7.le
  change c≤(m:ℝ)^7*C at hn
  change (m:ℝ)^7*winError e m<ε*c/3 at hs
  have E:C-G≤64*e*C+winError e m:=by
    simpa only [C,G,m,baseMass,graphMass,liveTilt,allCuts,winError,←add_assoc] using mode_window_deficit n m (liveHalf_pos n) e0 es hl
  have W:winError e m<ε/3*C:=by
    apply (lt_of_mul_lt_mul_left (a:=(m:ℝ)^7) _ m7.le)
    have k:=mul_le_mul_of_nonneg_left hn (show 0≤ε/3 by positivity)
    linarith only [hs,k]
  have Y:64*e≤ε/3:=by linarith only [ep]
  have Z:C-G<ε*C:=by
    nlinarith only [E,W,mul_le_mul_of_nonneg_right Y c0.le,mul_pos he c0]
  have V:G/C≤1:= (div_le_one c0).mpr (graphMass_le n)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr V)]
  change -(G/C-1)<ε
  have X:(C-G)/C<ε:=(div_lt_iff₀ c0).mpr Z
  rw [neg_sub]
  simpa only [sub_div,div_self c0.ne'] using X

theorem even_price_identity {n:ℕ} (H:Even n) (hp:0<baseMass n):
    (graphicalProbability n).toReal/(conjugateProbability n).toReal=graphMass n/baseMass n:=by
  let q:=liveTilt n
  have mass:0<(boltzLaw q).real (atArea n):=hp.trans_le (measureReal_mono Set.inter_subset_left)
  rw [graphical_conditional_probability q H,conjugate_conditional_probability q n,
      cond_apply MeasurableSet.of_discrete,cond_apply MeasurableSet.of_discrete,
      ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change ((boltzLaw q).real (atArea n))⁻¹*graphMass n/
    (((boltzLaw q).real (atArea n))⁻¹*baseMass n)=graphMass n/baseMass n
  field_simp [mass.ne',hp.ne']

/-- The probability relation in R007's ranked statement, at the
literal uniform distribution on partitions of the even integer 2n. -/
theorem graphical_among_conjugate :
    Tendsto (fun n=>(graphicalProbability (2*n)).toReal/(conjugateProbability (2*n)).toReal)
      atTop (𝓝 1) := by
  have twice:Tendsto (fun n:ℕ=>2*n) atTop atTop:=by
    apply tendsto_atTop.mpr
    intro b;filter_upwards [eventually_ge_atTop b] with n hn;omega
  apply (all_shifted_price_ratio.comp twice).congr'
  obtain ⟨c,cp,lower⟩:=actual_area_conjugate_poly
  filter_upwards [twice.eventually lower] with n hn
  have P:0<(liveHalf (2*n):ℝ)^7:=pow_pos (by exact_mod_cast liveHalf_pos (2*n)) _
  exact (even_price_identity (even_two_mul n) (pos_of_mul_pos_right (cp.trans_le hn) P.le)).symm
#print axioms graphical_among_conjugate
end KiwiLean.R007.Switch
