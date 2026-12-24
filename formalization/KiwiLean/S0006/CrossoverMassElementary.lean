import KiwiLean.S0006.CrossoverClipLower
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! Independent elementary uniform bounds on the normalization mass.
No slope moments, dominated convergence, or Gaussian matrix laws enter. -/
namespace KiwiLean.S0006
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal symmDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
set_option linter.unusedSectionVars false

lemma crossMass_finite (α : ℝ) (ha : 1/2<α) (ha1 : α≤3/5) :
    (volume : Measure (ℝ × F)) (crossOriginalProduct F α)≠⊤ := by
  let R := Real.sqrt (crossMaxSq α)
  have hα : 0<α := by linarith
  have hα' : α<1 := by linarith
  have hsub : crossOriginalProduct F α ⊆ Icc (-(5/2:ℝ)) (5/2) ×ˢ closedBall (0:F) R := by
    rintro ⟨z,y⟩ h
    change ‖y‖^2≤crossRadiusSq α z at h
    have hz := (crossover_nonempty_iff α z hα.le hα').mp ((sq_nonneg ‖y‖).trans h)
    have hz' : |z|≤(5/2:ℝ) := hz.trans ((div_le_iff₀ (sub_pos.mpr hα')).mpr (by linarith))
    refine ⟨abs_le.mp hz',?_⟩
    rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt (by unfold crossMaxSq; positivity)]
    exact h.trans (crossover_radius_max α z hα hα')
  exact measure_ne_top_of_subset hsub (isCompact_Icc.prod (isCompact_closedBall _ _)).measure_lt_top.ne

lemma crossMass_lower (n : ℕ) (hn : 100≤n) (hd : Module.finrank ℝ F=n-1)
    (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) :
    (3/4:ℝ)*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ)))≤
      (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let d := Module.finrank ℝ F
  let u := Real.sqrt (Real.sqrt (n:ℝ))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hu : 0<u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn0)
  have hu4 : u^4=(n:ℝ) := by dsimp [u]; rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hn0.le]
  have hs10 : (10:ℝ)≤Real.sqrt (n:ℝ) := by
    rw [←Real.sqrt_sq (by norm_num : (0:ℝ)≤10)]
    apply Real.sqrt_le_sqrt
    norm_num
    exact_mod_cast hn
  have hα : 1/2<α := by dsimp [α]; linarith [div_pos hκ (Real.sqrt_pos.mpr hn0)]
  have hα1 : α≤3/5 := by
    dsimp [α]
    have h := (div_le_iff₀ (Real.sqrt_pos.mpr hn0)).mpr (by linarith : κ≤(1/10:ℝ)*Real.sqrt n)
    linarith
  have hα0 : 0≤α := by linarith
  have hα2 : α^2≤1 := by nlinarith [pow_le_pow_left₀ hα0 (show α≤1 by linarith) 2]
  let r := 1-(1/16:ℝ)/(n:ℝ)
  let h := (1:ℝ)/(2*u)
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hr0 : 0≤r := by
    dsimp [r]
    have h := div_le_self (by norm_num : (0:ℝ)≤1/16) hn1
    linarith
  have hr1 : r≤1 := by dsimp [r]; exact sub_le_self _ (by positivity)
  have hh : 0<h := by dsimp [h]; positivity
  have hsub : Icc (-h) h ×ˢ closedBall (0:F) r ⊆ crossOriginalProduct F α := by
    rintro ⟨z,y⟩ ⟨hz,hy⟩
    have hzabs : |z|≤h := abs_le.mpr hz
    have hz4 := pow_le_pow_left₀ (abs_nonneg z) hzabs 4
    have he : |z|^4=z^4 := by rw [←abs_pow]; exact abs_of_nonneg (by positivity)
    rw [he] at hz4
    have hh4 : h^4=1/(16*(n:ℝ)) := by dsimp [h]; rw [div_pow,mul_pow,hu4]; norm_num
    rw [hh4] at hz4
    have hrad := crossRad_lower_simple α z hα0
    have hv : r≤crossRadiusSq α z := by
      have hh := mul_le_mul hα2 hz4 (by positivity : 0≤z^4) (by norm_num : 0≤(1:ℝ))
      change 1-(1/16:ℝ)/(n:ℝ)≤_
      rw [show (1/16:ℝ)/(n:ℝ)=1/(16*n) by ring]
      nlinarith [mul_nonneg (show 0≤2*α-1 by linarith) (sq_nonneg z)]
    have hyn : ‖y‖≤r := by simpa [mem_closedBall,dist_zero_right] using hy
    change ‖y‖^2≤crossRadiusSq α z
    exact (pow_le_pow_left₀ (norm_nonneg _) hyn 2).trans
      ((by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hr1 hr0 : r^2≤r).trans hv)
  have hvol := measureReal_mono hsub (crossMass_finite (F:=F) α hα hα1)
  rw [rectangle_volume (-h) h r (by linarith) hr0] at hvol
  have hdle : (d:ℝ)≤n := by dsimp [d]; rw [hd]; exact_mod_cast (Nat.sub_le n 1)
  have hpow : (3/4:ℝ)≤r^d := by
    dsimp [r]
    have hBern := one_add_mul_le_pow (show (-2:ℝ)≤ -((1/16:ℝ)/(n:ℝ)) by linarith [div_le_self (by norm_num : (0:ℝ)≤1/16) hn1]) d
    have hd' := mul_le_mul_of_nonneg_right hdle (show 0≤(1/16:ℝ)/(n:ℝ) by positivity)
    have he : (n:ℝ)*((1/16:ℝ)/(n:ℝ))=1/16 := by field_simp [hn0.ne']
    rw [he] at hd'
    rw [← sub_eq_add_neg] at hBern
    nlinarith
  have hV : 0≤(volume : Measure F).real (closedBall 0 1) := measureReal_nonneg
  have hpw := mul_le_mul_of_nonneg_right hpow (show 0≤(h-(-h))*(volume : Measure F).real (closedBall 0 1) by exact mul_nonneg (by linarith) hV)
  have hh2 : h-(-h)=1/u := by dsimp [h]; ring
  change _≤volume.real (crossOriginalProduct F α)
  rw [hh2] at hvol hpw
  change (3/4:ℝ)*(volume.real (closedBall (0:F) 1)/u)≤_
  calc
    _ = (3/4:ℝ)*(1/u*volume.real (closedBall (0:F) 1)) := by ring
    _ ≤ r^d*(1/u*volume.real (closedBall (0:F) 1)) := hpw
    _ = 1/u*r^d*volume.real (closedBall (0:F) 1) := by ring
    _ ≤ _ := hvol

set_option maxHeartbeats 500000 in
lemma crossMass_envelope (n : ℕ) (hn : 100≤n) (d : ℕ) (hd : d=n-1)
    (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) (z : ℝ)
    (hz : 0≤crossRadiusSq (1/2+κ/Real.sqrt (n:ℝ)) z) :
    (Real.sqrt (crossRadiusSq (1/2+κ/Real.sqrt (n:ℝ)) z))^d≤
      Real.exp 100*Real.exp (-(Real.sqrt (n:ℝ))*z^2) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let v := crossRadiusSq α z
  let r := Real.sqrt v
  let s := Real.sqrt (1+4*α*z^2)
  let p:=2*α-1
  let a:=Real.sqrt (n:ℝ)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha0 : 0<a := Real.sqrt_pos.mpr hn0
  have ha2 : a^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have ha10 : 10≤a := by rw [←Real.sqrt_sq (by norm_num : (0:ℝ)≤10)]; apply Real.sqrt_le_sqrt; norm_num; exact_mod_cast hn
  have hα : 1/2<α := by dsimp [α]; linarith [div_pos hκ ha0]
  have hα1 : α≤3/5 := by
    dsimp [α]
    have h := (div_le_iff₀ ha0).mpr (by linarith : κ≤(1/10:ℝ)*a)
    linarith
  have hα0 : 0<α := by linarith
  have hα' : α<1 := by linarith
  have hbound := (crossover_nonempty_iff α z hα0.le hα').mp hz
  have hb : |z|≤(5/2:ℝ) := hbound.trans ((div_le_iff₀ (sub_pos.mpr hα')).mpr (by linarith))
  have hb2 := pow_le_pow_left₀ (abs_nonneg z) hb 2
  rw [sq_abs] at hb2
  have hs0 : 0≤s := Real.sqrt_nonneg _
  have hs2 : s^2=1+4*α*z^2 := Real.sq_sqrt (by nlinarith [mul_nonneg hα0.le (sq_nonneg z)])
  have hs4 : s≤4 := by
    apply (sq_le_sq₀ hs0 (by norm_num)).mp
    rw [hs2]
    nlinarith [mul_le_mul hα1 hb2 (sq_nonneg z) (by norm_num : (0:ℝ)≤3/5)]
  have hden : (1+s)^2≤25 := by nlinarith [pow_le_pow_left₀ (show 0≤1+s by positivity) (show 1+s≤5 by linarith) 2]
  have hα2 : 1≤4*α^2 := by nlinarith [pow_le_pow_left₀ (show 0≤(1/2:ℝ) by norm_num) hα.le 2]
  have hcoef : z^4/25≤4*α^2*z^4/(1+s)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hden (show 0≤z^4/25 by positivity),mul_le_mul_of_nonneg_right hα2 (show 0≤z^4 by positivity)]
  have hv : v≤1+p*z^2-z^4/25 := by
    change 1+p*z^2-4*α^2*z^4/(1+s)^2≤_
    linarith
  have hR : 0≤r := Real.sqrt_nonneg _
  have hR2 : r^2=v := Real.sq_sqrt hz
  let q := p*z^2-z^4/25
  have hRexp : r≤Real.exp (q/2) := by
    apply (sq_le_sq₀ hR (Real.exp_pos _).le).mp
    rw [hR2,pow_two,←Real.exp_add]
    have he : q/2+q/2=q := by ring
    rw [he]
    apply hv.trans
    rw [show 1+p*z^2-z^4/25=q+1 by dsimp [q]; ring]
    exact Real.add_one_le_exp q
  have hrpow := pow_le_pow_left₀ hR hRexp d
  rw [← Real.exp_nat_mul] at hrpow
  have hdle : (d:ℝ)≤n := by rw [hd]; exact_mod_cast (Nat.sub_le n 1)
  have hdge : (n:ℝ)/2≤d := by
    rw [hd,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    have hn' : 2≤(n:ℝ) := by exact_mod_cast (show 2≤n by omega)
    linarith
  have hp0 : 0≤p := by dsimp [p]; linarith
  have hpdef : p=2*κ/a := by dsimp [p,α,a]; ring
  have hpbound : p≤2/a := by rw [hpdef]; exact div_le_div_of_nonneg_right (by linarith) ha0.le
  have hfirst : (d:ℝ)*p/2≤a := by
    have h := mul_le_mul hdle hpbound hp0 (Nat.cast_nonneg _)
    have he : (n:ℝ)*(2/a)=2*a := by field_simp [ha0.ne']; nlinarith only [ha2]
    rw [he] at h
    linarith
  have hsecond : (n:ℝ)/100≤(d:ℝ)/50 := by linarith
  have hpowExp : (d:ℝ)*(q/2)≤100-a*z^2 := by
    dsimp [q]
    have h₁ := mul_le_mul_of_nonneg_right hfirst (sq_nonneg z)
    have h₂ := mul_le_mul_of_nonneg_right hsecond (show 0≤z^4 by positivity)
    have he : (n:ℝ)*z^4=(a*z^2)^2 := by rw [mul_pow,ha2]; ring
    linarith only [h₁,h₂,he,sq_nonneg (a*z^2-100)]
  change r^d≤Real.exp 100*Real.exp (-a*z^2)
  calc
    _ ≤ Real.exp ((d:ℝ)*(q/2)) := hrpow
    _ ≤ Real.exp (100-a*z^2) := Real.exp_le_exp.mpr hpowExp
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

lemma crossMass_upper (n : ℕ) (hn : 100≤n) (hd : Module.finrank ℝ F=n-1)
    (κ : ℝ) (hκ : 0<κ) (hκ1 : κ≤1) :
    (volume : Measure (ℝ × F)).real (crossOriginalProduct F (1/2+κ/Real.sqrt (n:ℝ))) ≤
      (Real.exp 100*Real.sqrt Real.pi)*((volume : Measure F).real (closedBall 0 1)/Real.sqrt (Real.sqrt (n:ℝ))) := by
  let α : ℝ := 1/2+κ/Real.sqrt (n:ℝ)
  let T := crossOriginalProduct F α
  let a := Real.sqrt (n:ℝ)
  let V := (volume : Measure F) (closedBall 0 1)
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have ha0 : 0<a := Real.sqrt_pos.mpr hn0
  have hT : MeasurableSet T := by
    unfold T crossOriginalProduct crossRadiusSq
    exact measurableSet_le (by fun_prop) (by fun_prop)
  have hVfin : V≠⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hslice : ∀ z : ℝ, (volume : Measure F) (Prod.mk z ⁻¹' T)≤
      ENNReal.ofReal (Real.exp 100*Real.exp (-a*z^2))*V := by
    intro z
    by_cases hz : 0≤crossRadiusSq α z
    · let r := Real.sqrt (crossRadiusSq α z)
      have hr : 0≤r := Real.sqrt_nonneg _
      have hset : Prod.mk z ⁻¹' T=closedBall (0:F) r := by
        ext y
        change ‖y‖^2≤crossRadiusSq α z ↔ _
        rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg _) hr,Real.sq_sqrt hz]
      have hpow := crossMass_envelope n hn (Module.finrank ℝ F) hd κ hκ hκ1 z hz
      rw [hset,addHaar_closedBall' _ _ hr]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hpow) _
    · have hset : Prod.mk z ⁻¹' T=(∅:Set F) := by
        ext y
        simp only [mem_preimage,mem_empty_iff_false,iff_false]
        intro hy
        exact hz ((sq_nonneg ‖y‖).trans hy)
      rw [hset,measure_empty]
      exact bot_le
  have hGint : Integrable (fun z : ℝ => Real.exp 100*Real.exp (-a*z^2)) volume :=
    (integrable_exp_neg_mul_sq ha0).const_mul _
  have hG : ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp 100*Real.exp (-a*z^2)) ∂volume =
      ENNReal.ofReal (Real.exp 100*Real.sqrt (Real.pi/a)) := by
    rw [←ofReal_integral_eq_lintegral_ofReal hGint (Filter.Eventually.of_forall (fun _ => by positivity)),integral_const_mul,integral_gaussian]
  have hupper : (volume : Measure (ℝ × F)) T≤ENNReal.ofReal (Real.exp 100*Real.sqrt (Real.pi/a))*V := by
    change ((volume : Measure ℝ).prod (volume : Measure F)) T≤_
    rw [Measure.prod_apply hT]
    calc
      _ ≤ ∫⁻ z : ℝ, ENNReal.ofReal (Real.exp 100*Real.exp (-a*z^2))*V ∂volume := lintegral_mono hslice
      _ = _ := by rw [lintegral_mul_const _ (by fun_prop),hG]
  have hfin : ENNReal.ofReal (Real.exp 100*Real.sqrt (Real.pi/a))*V≠⊤ := by finiteness
  have hh := ENNReal.toReal_mono hfin hupper
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),Real.sqrt_div Real.pi_pos.le] at hh
  change (volume T).toReal≤(Real.exp 100*Real.sqrt Real.pi)*(V.toReal/Real.sqrt a)
  calc
    _ ≤ (Real.exp 100*(Real.sqrt Real.pi/Real.sqrt a))*V.toReal := hh
    _ = _ := by ring

end KiwiLean.S0006
#print axioms KiwiLean.S0006.crossMass_lower
#print axioms KiwiLean.S0006.crossMass_upper
