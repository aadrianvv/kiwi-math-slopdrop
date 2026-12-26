import KiwiLean.S0003.FiniteObstacleTrial
import KiwiLean.S0003.GreenRealBinomialUpper
import KiwiLean.S0003.FiniteOffsetUnitWitness
/-! Genuine first-variation upper bound for the Dirichlet capacity of a
finite union of displaced/shrunk Euclidean balls. The lower, independently
proved by individual true radial intersections, uses the same surface law.
The uniform quadratic error also covers dimension three. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Real Set Filter Metric MeasureTheory
open scoped RealInnerProductSpace ContDiff Topology
variable {ι H:Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

omit [Nontrivial H] in
theorem actual_angular_majorant_tangent (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (Y:ι→H) {B ζ:ℝ} (bd:∀i,‖Y i‖≤B) (zn:0≤ζ):
    ∃ K:ℝ,0≤K ∧ ∀δ:ℝ, 0<δ → δ≤1 → δ*B≤1/8 → ζ*δ≤1/4 →
      δ^2*log (Fintype.card ι)≤1/2 →
      starMajorantPrice μ β (softStarRadius δ ζ Y) (δ*B) ≤
        (β:ℝ)/2*(μ.toSphere.real univ+(β:ℝ)*δ*
          (∫e:sphere (0:H) 1,finiteAngularSupport Y e-ζ ∂μ.toSphere)+K*δ^2*μ.toSphere.real univ):=by
  classical
  have bn:0≤B:=(norm_nonneg _).trans (bd (Classical.choice ‹Nonempty ι›))
  have ln:0≤log (Fintype.card ι):=log_nonneg (by exact_mod_cast Fintype.card_pos (α:=ι))
  obtain ⟨K,kn,main⟩:=soft_radius_real_binomial_upper β (B+ζ) (log (Fintype.card ι)) B
    (add_nonneg bn zn) ln
  refine ⟨K,kn,?_⟩
  intro δ dp d1 off shr ent
  let T:=sphere (0:H) 1
  let q:=fun e:T=>finiteAngularSupport Y e-ζ
  have qi:Integrable q μ.toSphere:=integrableOn_univ.mp
    (((finiteAngularSupport_continuous Y).sub continuous_const).continuousOn.integrableOn_compact
      (μ:=μ.toSphere) isCompact_univ)
  have bd1:Integrable (fun e:T=>(1:ℝ)+(β:ℝ)*δ*q e+K*δ^2) μ.toSphere:=
    ((integrable_const _).add (qi.const_mul _)).add (integrable_const _)
  have pt (e:T):
      (softStarRadius δ ζ Y e.val)^(β:ℝ)+(softStarRadius δ ζ Y e.val)^((β:ℝ)-2)*(δ*B)^2≤
        1+(β:ℝ)*δ*q e+K*δ^2:=by
    let h:=finiteAngularSupport Y e
    let ht:=softVectorSupport δ Y e.val
    have unit:‖e.val‖=1:=by simpa only [T,Metric.mem_sphere,dist_zero_right] using e.property
    have hl:h≤ht:=by
      apply Finset.sup'_le
      intro i _
      exact softSupport_lower δ (fun j=>⟪e.val,Y j⟫) dp i
    have hh:ht≤h+δ*log (Fintype.card ι):=softSupport_upper δ (fun i=>⟪e.val,Y i⟫) h dp
      (fun i=>Finset.le_sup' (s:=Finset.univ) (f:=fun i=>⟪e.val,Y i⟫) (Finset.mem_univ i))
    have ab:|h-ζ|≤B+ζ:=calc
      _ ≤ |h|+|ζ|:=abs_sub _ _
      _ ≤ _:=by rw [abs_of_nonneg zn];exact add_le_add (finiteAngularSupport_bound Y bd e) le_rfl
    have rh:=softStarRadius_limits dp ζ Y bd unit
    have rl:1/2≤softStarRadius δ ζ Y e.val:=by linarith only [rh.1,off,shr]
    have ru:softStarRadius δ ζ Y e.val≤2:=by nlinarith only [rh.2,off,ent,mul_nonneg zn dp.le]
    simpa only [softStarRadius,Real.rpow_natCast,q,h,ht] using
      main δ h ht ζ dp.le d1 ab hl (by linarith only [hh]) rl ru
  have price:starMajorantPrice μ β (softStarRadius δ ζ Y) (δ*B)≤
      ∫e:T,(β:ℝ)/2*(1+(β:ℝ)*δ*q e+K*δ^2) ∂μ.toSphere:=by
    refine integral_mono_of_nonneg ?_ (bd1.const_mul _) ?_
    · apply Eventually.of_forall
      intro e
      have u:‖e.val‖=1:=by simpa only [T,Metric.mem_sphere,dist_zero_right] using e.property
      have ll:0≤softStarRadius δ ζ Y e.val:=by
        have b:=(softStarRadius_limits dp ζ Y bd u).1
        linarith only [b,off,shr]
      exact mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg ll _)
        (mul_nonneg (Real.rpow_nonneg ll _) (sq_nonneg _)))
    · exact Eventually.of_forall (fun e=>mul_le_mul_of_nonneg_left (pt e) (by positivity))
  apply price.trans_eq
  rw [integral_const_mul]
  congr 1
  rw [integral_add (f:=fun e:T=>(1:ℝ)+(β:ℝ)*δ*q e) (g:=fun _:T=>K*δ^2)
      ((integrable_const _).add (qi.const_mul _)) (integrable_const _),
    integral_add (f:=fun _:T=>(1:ℝ)) (g:=fun e:T=>(β:ℝ)*δ*q e)
      (integrable_const _) (qi.const_mul _),integral_const_mul,integral_const,integral_const]
  simp only [Measure.real,smul_eq_mul,q]
  ring

theorem actual_finite_obstacle_tangent_upper (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ)
    (bp:0<β) (dim:Module.finrank ℝ H=β+2) (Y:ι→H) {B ζ:ℝ} (zn:0≤ζ) (bd:∀i,‖Y i‖≤B):
    ∃ K:ℝ,0≤K ∧ ∀δ:ℝ,0<δ → δ≤1 → δ*B≤1/8 → ζ*δ≤1/4 →
      δ^2*log (Fintype.card ι)≤1/2 →
      smoothCapacity μ (⋃i,closedBall (δ • Y i) (1-ζ*δ)) ≤
        (β:ℝ)/2*(μ.toSphere.real univ+(β:ℝ)*δ*
          (∫e:sphere (0:H) 1,finiteAngularSupport Y e-ζ ∂μ.toSphere)+K*δ^2*μ.toSphere.real univ):=by
  obtain ⟨K,kn,est⟩:=actual_angular_majorant_tangent μ β Y bd zn
  exact ⟨K,kn,fun δ hp h1 ho hs he=>(actual_finite_obstacle_capacity_upper μ β bp dim Y hp ho hs zn bd).trans
    (est δ hp h1 ho hs he)⟩

#print axioms actual_angular_majorant_tangent
#print axioms actual_finite_obstacle_tangent_upper
end KiwiLean.S0003

