import KiwiLean.S0002.FirstCoefficientControl
import KiwiLean.S0002.IntegratedSpeedTaylor
import KiwiLean.S0002.SpeedComparison

/-! Any actual path competitive with the round threshold automatically has
quadratically small round-speed excess. This bootstrap estimates the first
coefficient by the selected circle, rather than assuming a differentiable
branch of minimizing geodesics. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Metric Filter MeasureTheory Spectral Pullback
open scoped Topology Interval

theorem close_competitors (F : E→ℝ) (hF : ContDiff ℝ 1 F) :
    ∀ᶠ ε : ℝ in 𝓝 0,∀ c : RoundSpeedLoop E,inducedLength F ε c≤period+ε^2 →
      c.speed≤2 ∧ (5/12:ℝ)*period^2*(c.speed^2-1)≤(1/100:ℝ)^2 := by
  obtain ⟨C,_,H⟩ := round_length_comparison F hF
  let M (ε : ℝ) := Real.exp (C*|ε|)*(period+ε^2)/period
  have P : 0<period := by positivity
  have Z : M 0=1 := by simp [M,P.ne']
  have mc : Continuous M := by unfold M;fun_prop
  have O : ∀ᶠ ε : ℝ in 𝓝 0,M ε<2 := mc.continuousAt (Iio_mem_nhds (by rw [Z];norm_num))
  have pr : Continuous (fun ε : ℝ ↦ (5/12:ℝ)*period^2*((M ε)^2-1)) := by fun_prop
  have U : ∀ᶠ ε : ℝ in 𝓝 0,(5/12:ℝ)*period^2*((M ε)^2-1)<(1/100:ℝ)^2 :=
    pr.continuousAt (Iio_mem_nhds (by rw [Z];norm_num))
  filter_upwards [O,U] with ε O U
  intro c hc
  have L := (H ε c).1.trans hc
  have pp := Real.exp_pos (C*|ε|)
  have sM : c.speed≤M ε := by
    apply (le_div_iff₀ P).2
    simpa [period,Real.exp_neg,←mul_assoc,pp.ne',mul_comm c.speed] using mul_le_mul_of_nonneg_left L pp.le
  exact ⟨sM.trans O.le, (mul_le_mul_of_nonneg_left
    (sub_le_sub_right ((sq_le_sq₀ c.pos.le (c.pos.le.trans sM)).2 sM) 1) (by positivity)).trans U.le⟩

private theorem second_coefficient_bound (F : E→ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ B : ℝ,0≤B ∧ ∀c : RoundSpeedLoop E,|∫ t in (0:ℝ)..period,jet₂ F (unitPair c t)|≤B := by
  have ck := (isCompact_sphere (0:E) 1).prod (isCompact_sphere (0:E) 1)
  obtain ⟨M,hm⟩ := ck.exists_bound_of_continuousOn (observable_continuity F hF 0).2.2.1.continuousOn
  have P : 0≤period := by positivity
  refine ⟨|M| * period,by positivity,?_⟩
  intro c
  have bd := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a:=(0:ℝ)) (b:=period)
    (f:=fun t ↦ jet₂ F (unitPair c t)) (C:=|M|) (by
      rw [uIoc_of_le P,←ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [unitPair_on c] with t ht;exact (hm _ ht).trans (le_abs_self _))
  simpa only [Real.norm_eq_abs,sub_zero,abs_of_nonneg P] using bd

/-- Uniform O(ε²) round excess from the actual physical length cut. -/
theorem competitive_round_excess (F : E→ℝ) (hF : ContDiff ℝ 3 F) :
    ∃ K : ℝ,0≤K ∧ ∀ᶠ ε : ℝ in 𝓝 0,∀ c : RoundSpeedLoop E,
    inducedLength F ε c≤period+ε^2 → c.speed^2-1≤K*ε^2 := by
  have h1 : ContDiff ℝ 1 F := hF.of_le (by decide)
  obtain ⟨C,c0,tay⟩ := inducedLength_taylor F hF
  obtain ⟨D,d0,bd⟩ := second_coefficient_bound F h1
  obtain ⟨B,b0,first⟩ := first_coefficient_near_circle F h1
  let A := 3*(1+2*D+2*period*C)
  let N := 6*B
  have p : 0<period := by positivity
  have p1 : 1≤period := by dsimp [period];linarith [Real.two_le_pi]
  refine ⟨2*A+N^2,by dsimp [A,N];positivity,?_⟩
  have lt1 : ∀ᶠ ε : ℝ in 𝓝 0,|ε|<1 := continuous_abs.continuousAt (Iio_mem_nhds (show |(0:ℝ)|<1 by norm_num))
  have near : ∀ᶠ ε : ℝ in 𝓝 0,|ε|≤1 := lt1.mono fun _ h ↦ h.le
  filter_upwards [near,close_competitors F h1] with ε small loc
  intro c hc
  obtain ⟨s2,cl⟩ := loc c hc
  let δ := c.speed^2-1
  let s := c.speed
  let J := ∫ t in (0:ℝ)..period,jet₁ F (unitPair c t)
  let H := ∫ t in (0:ℝ)..period,jet₂ F (unitPair c t)
  have ss : 1≤s := round_speed_ge_one c
  have sq0 : 0≤δ := by dsimp [δ];nlinarith only [ss,sq_nonneg (s-1)]
  have t := (abs_le.mp (tay ε small c)).1
  change -(s*period*C*|ε|^3)≤ inducedLength F ε c-s*(period+ε*J+ε^2*H) at t
  have j := first c cl
  have h := bd c
  have eq1 : -(ε*J)≤|ε| * (B*sqrt δ) :=
    (neg_le_abs _).trans ((abs_mul ε J).le.trans (mul_le_mul_of_nonneg_left j (abs_nonneg ε)))
  have eq2 : -(ε^2*H)≤ε^2*D :=
    (neg_le_abs _).trans ((show |ε^2*H|=ε^2*|H| by rw [abs_mul,abs_of_nonneg (sq_nonneg _)]).le.trans
      (mul_le_mul_of_nonneg_left h (sq_nonneg _)))
  have cub : |ε|^3≤ε^2 := by
    calc _ = ε^2*|ε| := by rw [pow_succ,sq_abs]
         _ ≤ ε^2*1 := mul_le_mul_of_nonneg_left small (sq_nonneg _)
         _ = _ := mul_one _
  have jl := (mul_le_mul_of_nonneg_left eq1 c.pos.le).trans
    (mul_le_mul_of_nonneg_right s2 (mul_nonneg (abs_nonneg _) (mul_nonneg b0 (sqrt_nonneg _))))
  have hl := (mul_le_mul_of_nonneg_left eq2 c.pos.le).trans
    (mul_le_mul_of_nonneg_right s2 (mul_nonneg (sq_nonneg _) d0))
  have cr := (mul_le_mul_of_nonneg_left cub (mul_nonneg (mul_nonneg c.pos.le p.le) c0)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s2 p.le) c0) (sq_nonneg ε))
  have ex3 : δ≤3*(s-1) := by
    change s^2-1≤3*(s-1)
    nlinarith only [mul_nonneg (sub_nonneg.mpr ss) (sub_nonneg.mpr s2)]
  have div : s-1≤period*(s-1) := le_mul_of_one_le_left (sub_nonneg.mpr ss) p1
  have raw : δ≤A*ε^2+N*|ε| * sqrt δ := by
    dsimp [A,N]
    linarith only [ex3,div,hc,t,jl,hl,cr]
  have z := sq_nonneg (sqrt δ-N*|ε|)
  rw [sub_sq,mul_pow,sq_sqrt sq0,sq_abs] at z
  change δ≤_
  nlinarith only [z,raw]

#print axioms competitive_round_excess
end
end KiwiLean.S0002.PhysicalFourier
