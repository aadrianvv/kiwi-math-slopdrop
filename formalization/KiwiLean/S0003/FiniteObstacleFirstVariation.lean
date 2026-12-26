import KiwiLean.S0003.FiniteObstacleTangentUpper
/-! Genuine first variation of smooth variational Dirichlet capacity, at
the coincident-ball configuration. The limit is for the original sets, not
an angular proxy, and the original ambient Haar normalization is retained. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

theorem actual_finite_obstacle_first_variation (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (Y:ι→H) (ζ:ℝ) (zn:0≤ζ):
    Tendsto (fun δ:ℝ=>(smoothCapacity μ (⋃i,closedBall (δ • Y i) (1-ζ*δ))-
        ((β:ℝ)/2)*μ.toSphere.real univ)/δ)
      (𝓝[>]0) (𝓝 (((β:ℝ)^2/2)*(∫e:sphere (0:H) 1,finiteAngularSupport Y e-ζ ∂μ.toSphere))):=by
  classical
  let B:=Finset.univ.sup' Finset.univ_nonempty (fun i=>‖Y i‖)
  have bd (i:ι):‖Y i‖≤B:=Finset.le_sup' (s:=Finset.univ) (f:=fun i=>‖Y i‖) (Finset.mem_univ _)
  let S:=μ.toSphere.real univ
  let U:=∫e:sphere (0:H) 1,finiteAngularSupport Y e-ζ ∂μ.toSphere
  let P:=(β:ℝ)^2/2*U
  obtain ⟨K,_,upper⟩:=actual_finite_obstacle_tangent_upper μ β bp dim Y zn bd
  have t:Tendsto (fun t:ℝ=>t) (𝓝[>]0) (𝓝 0):=continuousWithinAt_id
  have s1:∀ᶠ δ:ℝ in 𝓝[>]0,δ<1:=t.eventually_lt_const zero_lt_one
  have s2:∀ᶠ δ:ℝ in 𝓝[>]0,δ*B<1/8:=(t.mul_const B).eventually_lt_const (by norm_num)
  have s3:∀ᶠ δ:ℝ in 𝓝[>]0,ζ*δ<1/4:=(t.const_mul ζ).eventually_lt_const (by norm_num)
  have s4:∀ᶠ δ:ℝ in 𝓝[>]0,δ^2*log (Fintype.card ι)<1/2:=
    ((t.pow 2).mul_const _).eventually_lt_const (by norm_num)
  let C:=(β:ℝ)^2*B^2*S
  let D:=(β:ℝ)/2*K*S
  have low:Tendsto (fun t:ℝ=>P-C*t) (𝓝[>]0) (𝓝 P):=by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds.sub (t.const_mul C):
      Tendsto (fun t:ℝ=>P-C*t) (𝓝[>]0) (𝓝 (P-C*0)))
  have high:Tendsto (fun t:ℝ=>P+D*t) (𝓝[>]0) (𝓝 P):=by
    simpa only [mul_zero,add_zero] using (tendsto_const_nhds.add (t.const_mul D):
      Tendsto (fun t:ℝ=>P+D*t) (𝓝[>]0) (𝓝 (P+D*0)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low high ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,s2,s3] with δ hd h2 h3
    have dpos:0<δ:=hd
    have l:=actual_offset_union_tangent (Finset.univ:Finset ι) Finset.univ_nonempty Y μ β bp dim
      zn dpos.le h3.le h2.le (fun i _=>bd i)
    simp only [Finset.mem_univ,iUnion_true] at l
    rw [le_div_iff₀ dpos]
    change _≤smoothCapacity μ _-((β:ℝ)/2)*S
    change (β:ℝ)/2*(S+(β:ℝ)*δ*U-(β:ℝ)*(2*B^2*δ^2)*S)≤_ at l
    dsimp only [P,C]
    linarith only [l]
  · filter_upwards [self_mem_nhdsWithin,s1,s2,s3,s4] with δ hd h1 h2 h3 h4
    have dpos:0<δ:=hd
    have u:=upper δ dpos h1.le h2.le h3.le h4.le
    rw [div_le_iff₀ dpos]
    change _≤(β:ℝ)/2*(S+(β:ℝ)*δ*U+K*δ^2*S) at u
    dsimp only [P,D]
    linarith only [u]

#print axioms actual_finite_obstacle_first_variation
end KiwiLean.S0003
