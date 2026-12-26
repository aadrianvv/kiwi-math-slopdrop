import KiwiLean.S0003.BallTestIntegral
/-! Genuine capacity gain up to fifty radii, uniform in direction and Haar normalization. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open MeasureTheory Metric Set
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [Nontrivial H]

def polarCapShare (d:ℕ):ℝ := (49/50:ℝ)*(Measure.toSphereBallBound d (1/50):ℝ)/d

theorem polarCapShare_pos {d:ℕ} (d0:0<d):0<polarCapShare d := by
  unfold polarCapShare
  have p:0<(Measure.toSphereBallBound d (1/50):ℝ):=by exact_mod_cast Measure.toSphereBallBound_pos d (1/50)
  positivity

theorem polarCapShare_le (μ:Measure H) [μ.IsAddHaarMeasure] (e:sphere (0:H) 1) :
    μ.toSphere.real univ * polarCapShare (Module.finrank ℝ H) ≤
      (49/50:ℝ)* μ.toSphere.real (ball e (1/50:ℝ)) := by
  have d0:0<(Module.finrank ℝ H:ℝ):=Nat.cast_pos.mpr Module.finrank_pos
  rw [μ.toSphere_real_apply_univ]
  calc
    _ = (49/50:ℝ)*((Measure.toSphereBallBound (Module.finrank ℝ H) (1/50):ℝ)*μ.real (ball (0:H) 1)) := by
      unfold polarCapShare
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (μ.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball (by norm_num : (0:ℝ)<1/50) e) (by norm_num)

theorem actual_near_ball_energy (μ:Measure H) [μ.IsAddHaarMeasure] (β:ℕ) (bp:0<β)
    (dim:Module.finrank ℝ H-1=β+1) (F:H→ℝ) (D:H→H→L[ℝ]ℝ)
    (hd:∀x,HasFDerivAt F (D x) x) (dc:Continuous D) (e:sphere (0:H) 1)
    {t T:ℝ} (t0:0≤t) (t50:t≤50) (T50:50≤T)
    (dom:∀x∈(closedBall (0:H) 1 ∪ closedBall (t • (e:H)) 1),1≤F x)
    (vanish:∀θ:H, ‖θ‖=1→F (T • θ)=0) :
    (β:ℝ)*μ.toSphere.real univ*(1+polarCapShare (Module.finrank ℝ H)*t) ≤ ballDirichlet μ D 0 T := by
  let s:=ball e (1/50:ℝ)
  let f:=fun θ:sphere (0:H) 1=>rayRead β D θ.val T
  have fi:Integrable f μ.toSphere:=by
    simpa only [integrableOn_univ] using
      (rayRead_continuous β D dc T).continuousOn.integrableOn_compact (μ:=μ.toSphere) isCompact_univ
  have ms:MeasurableSet s := measurableSet_ball
  let G:ℝ:=(β:ℝ)*(49*t/50)
  have ig:Integrable (s.indicator (fun _=>G)) μ.toSphere := (integrable_const G).indicator ms
  have m (θ:sphere (0:H) 1): (β:ℝ)+s.indicator (fun _=>G) θ ≤ f θ :=by
    have mass (z:sphere (0:H) 1):‖(z:H)‖=1:=by simpa only [Metric.mem_sphere,dist_zero_right] using z.property
    have p:=two_ball_ray_floor β bp F D hd dc (mass e) t0 t50 T50 dom vanish (mass θ)
    by_cases h:θ∈s
    · rw [indicator_of_mem h]; change (β:ℝ)+β*(49*t/50)≤_
      convert p.2 h.le using 1; ring
    · rw [indicator_of_notMem h,add_zero];exact p.1
  have q:=integral_mono ((integrable_const (β:ℝ)).add ig) fi m
  have t0':0≤T:=by linarith
  have v:=actual_centered_energy μ β dim D dc 0 t0'
  simp only [zero_add] at v
  change (∫ θ:sphere (0:H) 1,(β:ℝ)+s.indicator (fun _=>G) θ ∂μ.toSphere)≤_ at q
  rw [integral_add (integrable_const _) ig,integral_const,integral_indicator_const _ ms] at q
  change μ.toSphere.real univ * β + μ.toSphere.real s * G ≤ ∫θ:sphere (0:H) 1,f θ ∂μ.toSphere at q
  rw [v]
  have z:=mul_le_mul_of_nonneg_right (polarCapShare_le μ e) (mul_nonneg (Nat.cast_nonneg β) t0)
  dsimp only [s, f, G] at q
  nlinarith only [q,z]

#print axioms actual_near_ball_energy
end KiwiLean.S0003
