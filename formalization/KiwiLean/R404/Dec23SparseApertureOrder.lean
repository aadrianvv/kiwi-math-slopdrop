import KiwiLean.R404.Dec23SignedAreaEnvelopeSum
/-! Correct nested aperture order for a bounded signed volume test:
outer giant-safe rings, then a short genuine root core, then the
critical cell scale. Root-cell conditioning never asks for an L² bound
on unguarded total mass or for a uniform-in-aperture weak limit. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory
open scoped ENNReal Classical Topology

private theorem positive_tiny {f:ℝ→ℝ}(small:Tendsto f (𝓝[>]0) (𝓝 0))
    {u ε:ℝ}(up:0<u)(ep:0<ε): ∃s:ℝ,0<s ∧ s<u ∧ f s<ε:=by
  have H:∀ᶠ s in 𝓝[>] (0:ℝ),s<u:=(eventually_lt_nhds up).filter_mono nhdsWithin_le_nhds
  exact ((show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).and (H.and (small.eventually (eventually_lt_nhds ep)))).exists

private theorem aperture_power_vanish {a c:ℝ}(ap:0<a):
    Tendsto (fun u:ℝ=>(c*u)^a) (𝓝[>]0) (𝓝 0):=by
  have H:ContinuousAt (fun x:ℝ=>x^a) 0:=Real.continuousAt_rpow_const _ _ (Or.inr ap.le)
  have C:Tendsto (fun u:ℝ=>c*u) (𝓝[>]0) (𝓝 0):=by
    simpa only [id_eq,mul_zero] using ((tendsto_id: Tendsto id (𝓝 (0:ℝ)) _) |>.mono_left nhdsWithin_le_nhds).const_mul c
  simpa only [Function.comp_def,Real.zero_rpow ap.ne'] using H.tendsto.comp C

/-- All constants may depend arbitrarily on the outer crop size and the
cap, and the factor multiplying the fine error may blow up like β^{-2}.
This does not require the signed disk/critical area approximation to be
uniform as the number of fixed vertices increases. -/
theorem nested_real_apertures (A L C S G:ℝ){q:ℝ}(qp:0<q)(q1:q≤1)
    {e:ℝ→ℝ}(fine:Tendsto e (𝓝[>]0) (𝓝 0)) {ε:ℝ}(ep:0<ε):
    ∃n:ℕ,∀B:ℝ,0<B→∃β:ℝ,0<β ∧ β<B ∧
      ∀(outerArea v:ℝ),0<v→∃γ:ℝ,0<γ ∧ γ<min v (β/32) ∧
      A*(1-q)^n+e γ+2*G*β^(2*volumeExponent-2)+(L/4)*(outerArea/β^2)*e γ+
        L*C*((16*γ)^(2-2*armExponent)+(S*β)^(2-2*armExponent))<ε:=by
  have ap:0<2-2*armExponent:=by norm_num [armExponent]
  have dp:0<2*volumeExponent-2:=by norm_num [volumeExponent]
  have third:0<ε/3:=by positivity
  have nsmall:Tendsto (fun n:ℕ=>A*(1-q)^n) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr q1) (by linarith only [qp]:1-q<1)).const_mul A
  obtain ⟨n,np⟩:=(nsmall.eventually (eventually_lt_nhds third)).exists
  refine ⟨n,fun B Bp=>?_⟩
  have bs:Tendsto (fun z:ℝ=>2*G*z^(2*volumeExponent-2)+L*C*(S*z)^(2-2*armExponent)) (𝓝[>]0) (𝓝 0):=by
    simpa only [one_mul,mul_zero,add_zero] using (((aperture_power_vanish (c:=1) dp).const_mul (2*G)).add ((aperture_power_vanish (c:=S) ap).const_mul (L*C)))
  obtain ⟨β,bp,bb,cost⟩:=positive_tiny bs Bp third
  refine ⟨β,bp,bb,fun V v vp=>?_⟩
  have fs:Tendsto (fun z:ℝ=>e z+(L/4)*(V/β^2)*e z+L*C*(16*z)^(2-2*armExponent)) (𝓝[>]0) (𝓝 0):=by
    simpa only [mul_zero,add_zero] using ((fine.add (fine.const_mul ((L/4)*(V/β^2)))).add ((aperture_power_vanish (c:=16) ap).const_mul (L*C)))
  obtain ⟨γ,gp,gb,gcost⟩:=positive_tiny fs (lt_min vp (div_pos bp (by norm_num : (0:ℝ)<32))) third
  refine ⟨γ,gp,gb,?_⟩
  linarith only [np,cost,gcost]

#print axioms nested_real_apertures
end KiwiLean.R404.Triangular.RecordCross
end
