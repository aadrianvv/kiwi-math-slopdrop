import KiwiLean.S0006.VariableGauge
import Mathlib.Analysis.Convex.Mul

/-! A bounded analytic latitude perturbation: the amplitude is O(1/m),
while the equatorial second difference remains of fixed size. This avoids
the badly conditioned transverse Gram matrices in proportional-dimensional
sampling. All convexity here follows from a weighted scalar variance bound. -/
namespace KiwiLean.S0006
open Set

noncomputable def satLatitude (α : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  α/(m:ℝ)*(1-(1-t^2)^m)

noncomputable def satResidual (m : ℕ) (u : ℝ) : ℝ :=
  u-(1-(1-u)^m)/(m:ℝ)

private lemma power_gap_upper (m : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    b^m-a^m ≤ (m:ℝ)*(b-a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₀ := pow_le_pow_left₀ ha hab m
    have h₁ := pow_le_one₀ ha (hab.trans hb) (n:=m)
    have h₂ := mul_le_mul_of_nonneg_left ih (ha.trans hab)
    have h₃ := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h₀)
    have h₄ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hab)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    nlinarith

lemma satResidual_mono (m : ℕ) (hm : 0 < m) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    satResidual m u ≤ satResidual m v := by
  have hh := power_gap_upper m (a := 1-v) (b := 1-u) (by linarith) (by linarith) (by linarith)
  have hc : 0 < (m:ℝ) := by exact_mod_cast hm
  dsimp [satResidual]
  have h : ((1-u)^m-(1-v)^m)/(m:ℝ) ≤ v-u := (div_le_iff₀ hc).mpr (by nlinarith)
  linear_combination h

lemma satResidual_jensen (m : ℕ) {u v p q : ℝ} (hu : u ≤ 1) (hv : v ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    satResidual m (p*u+q*v) ≤ p*satResidual m u+q*satResidual m v := by
  have hcv := (convexOn_pow (𝕜 := ℝ) m).2
    (show 1-u ∈ Ici (0:ℝ) by exact sub_nonneg.mpr hu)
    (show 1-v ∈ Ici (0:ℝ) by exact sub_nonneg.mpr hv) hp hq hpq
  have hcv' : (1-(p*u+q*v))^m ≤ p*(1-u)^m+q*(1-v)^m := by
    simpa only [smul_eq_mul,show p*(1-u)+q*(1-v)=1-(p*u+q*v) by nlinarith] using hcv
  have hd := div_le_div_of_nonneg_right hcv' (show (0:ℝ)≤m by positivity)
  dsimp [satResidual]
  linear_combination hd + (m:ℝ)⁻¹*hpq

lemma satLatitude_bounds (α : ℝ) (ha : 0 ≤ α) (m : ℕ) {t : ℝ} (ht : t^2≤1) :
    0 ≤ satLatitude α m t ∧ satLatitude α m t ≤ α/(m:ℝ) := by
  have h₀ : 0 ≤ 1-t^2 := by linarith
  have h₁ : 1-t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have hp := pow_le_one₀ h₀ h₁ (n:=m)
  have hp₀ := pow_nonneg h₀ m
  have hc : 0 ≤ α/(m:ℝ) := by positivity
  dsimp [satLatitude]
  exact ⟨mul_nonneg hc (sub_nonneg.mpr hp),by nlinarith [mul_nonneg hc hp₀]⟩

lemma satLatitude_mono (α : ℝ) (ha : 0 ≤ α) (m : ℕ) {t u : ℝ} (htu : t^2 ≤ u^2) (hu : u^2 ≤ 1) :
    satLatitude α m t ≤ satLatitude α m u := by
  have hpow := pow_le_pow_left₀ (show 0 ≤ 1-u^2 by linarith)
    (show 1-u^2 ≤ 1-t^2 by linarith) m
  exact mul_le_mul_of_nonneg_left (by linarith) (show 0 ≤ α/(m:ℝ) by positivity)

lemma satLatitude_variance (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (hm : 0 < m)
    {t u p q : ℝ} (ht : t^2 ≤ 1) (hu : u^2 ≤ 1) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) :
    p*satLatitude α m t+q*satLatitude α m u-satLatitude α m (p*t+q*u) ≤
      α*p*q*(t-u)^2 := by
  have hW : p*t^2+q*u^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left ht hp,mul_le_mul_of_nonneg_left hu hq]
  have hvar : p*t^2+q*u^2-(p*t+q*u)^2 = p*q*(t-u)^2 := by
    rw [show q=1-p by linarith]
    ring
  have hW' : (p*t+q*u)^2 ≤ p*t^2+q*u^2 := by nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (t-u))]
  have hh := (satResidual_mono m hm (sq_nonneg _) hW' hW).trans (satResidual_jensen m ht hu hp hq hpq)
  have hh' := mul_le_mul_of_nonneg_left hh ha
  dsimp [satResidual,satLatitude] at hh' ⊢
  linear_combination hh' + α*hvar

section Gauge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def satGauge (α : ℝ) (m : ℕ) (ell : E →ₗ[ℝ] ℝ) (x : E) : ℝ :=
  ‖x‖*(1-satLatitude α m (ell x/‖x‖))

@[simp] lemma satGauge_zero (α : ℝ) (m : ℕ) (ell : E →ₗ[ℝ] ℝ) : satGauge α m ell 0=0 := by
  simp [satGauge]

lemma satGauge_smul (α : ℝ) (m : ℕ) (ell : E →ₗ[ℝ] ℝ) (x : E) (t : ℝ) (ht : 0 ≤ t) :
    satGauge α m ell (t • x) = t*satGauge α m ell x := by
  by_cases hx : x=0
  · simp [hx]
  by_cases h0 : t=0
  · simp [h0]
  have hn := norm_ne_zero_iff.mpr hx
  have hrat : (t*ell x)/(t*‖x‖)=ell x/‖x‖ := by field_simp [h0,hn]
  simp only [satGauge,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,map_smul,smul_eq_mul,hrat]
  ring

lemma sat_normalized_bound (ell : E →ₗ[ℝ] ℝ) (h : ∀ x, (ell x)^2≤‖x‖^2) (x : E) :
    (ell x/‖x‖)^2≤1 := by
  by_cases hx : x=0
  · simp [hx]
  rw [div_pow,div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx)),one_mul]
  exact h x

lemma satGauge_bounds (α : ℝ) (ha : 0 ≤ α) (m : ℕ) (ell : E →ₗ[ℝ] ℝ)
    (h : ∀ x, (ell x)^2≤‖x‖^2) (x : E) :
    (1-α/(m:ℝ))*‖x‖ ≤ satGauge α m ell x ∧ satGauge α m ell x ≤ ‖x‖ := by
  obtain ⟨h₀,h₁⟩ := satLatitude_bounds α ha m (sat_normalized_bound ell h x)
  dsimp [satGauge]
  constructor <;> nlinarith [mul_nonneg (norm_nonneg x) h₀,mul_le_mul_of_nonneg_left h₁ (norm_nonneg x)]

/-- Convexity threshold uniform over all dimensions. The small extra cost
α/m is precisely the perspective error from the clipped latitude profile. -/
theorem satGauge_add_le (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (m : ℕ) (hm : 0 < m)
    (hbudget : 2*β+α/(m:ℝ)≤1) (ell : E →ₗ[ℝ] ℝ)
    (h : ∀ x, (ell x)^2≤‖x‖^2)
    (hweighted : ∀ x, α*(ell x)^2≤β*‖x‖^2) (x y : E) :
    satGauge α m ell (x+y) ≤ satGauge α m ell x+satGauge α m ell y := by
  by_cases hx : x=0
  · simp [hx]
  by_cases hy : y=0
  · simp [hy]
  by_cases hxy : x+y=0
  · have hε : 0 ≤ 1-α/(m:ℝ) := by linarith
    have h₀ := (satGauge_bounds α ha m ell h x).1
    have h₁ := (satGauge_bounds α ha m ell h y).1
    rw [hxy,satGauge_zero]
    nlinarith [mul_nonneg hε (norm_nonneg x),mul_nonneg hε (norm_nonneg y)]
  let r := ‖x‖
  let s := ‖y‖
  let d := ‖x+y‖
  let w := r+s
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hs : 0 < s := norm_pos_iff.mpr hy
  have hd : 0 < d := norm_pos_iff.mpr hxy
  have hw : 0 < w := add_pos hr hs
  have hdw : d ≤ w := norm_add_le _ _
  let f := satLatitude α m
  let A := ell x+ell y
  have hpq : r/w+s/w=1 := by dsimp [w]; field_simp
  have havg : r/w*(ell x/r)+s/w*(ell y/s)=A/w := by
    dsimp [A]; field_simp [hr.ne',hs.ne',hw.ne']
  have hv := satLatitude_variance α ha m hm (sat_normalized_bound ell h x) (sat_normalized_bound ell h y)
    (div_nonneg hr.le hw.le) (div_nonneg hs.le hw.le) hpq
  change r/w*f (ell x/r)+s/w*f (ell y/s)-f (r/w*(ell x/r)+s/w*(ell y/s)) ≤ α*(r/w)*(s/w)*(ell x/r-ell y/s)^2 at hv
  rw [havg] at hv
  have hvar : r*f (ell x/r)+s*f (ell y/s)-w*f (A/w) ≤ α*(r*s/w)*(ell x/r-ell y/s)^2 := by
    have hh := mul_le_mul_of_nonneg_left hv hw.le
    convert hh using 1 <;> field_simp [hw.ne']
  have hwtd := hweighted ((r⁻¹:ℝ) • x - (s⁻¹:ℝ) • y)
  simp only [map_sub,map_smul,smul_eq_mul,← div_eq_inv_mul] at hwtd
  have hscaled := mul_le_mul_of_nonneg_left hwtd (show 0≤r*s/w by positivity)
  have hident : r*s/w*‖(r⁻¹:ℝ) • x - (s⁻¹:ℝ) • y‖^2 =
      (w^2-d^2)/w := by
    change ‖x‖*‖y‖/w*‖(‖x‖⁻¹:ℝ) • x - (‖y‖⁻¹:ℝ) • y‖^2 = _
    rw [div_mul_eq_mul_div,scaled_diff_norm x y hx hy]
  have hvar' : r*f (ell x/r)+s*f (ell y/s)-w*f (A/w) ≤ β*((w^2-d^2)/w) := by
    have hh : α*(r*s/w)*(ell x/r-ell y/s)^2 ≤ β*(r*s/w*‖(r⁻¹:ℝ) • x - (s⁻¹:ℝ) • y‖^2) := by
      convert hscaled using 1 <;> ring
    rw [hident] at hh
    exact hvar.trans hh
  have hvar'' : r*f (ell x/r)+s*f (ell y/s)-w*f (A/w) ≤ 2*β*(w-d) := by
    apply hvar'.trans
    have hf : (w^2-d^2)/w ≤ 2*(w-d) := (div_le_iff₀ hw).mpr (by nlinarith [sq_nonneg (w-d)])
    nlinarith [mul_le_mul_of_nonneg_left hf hb]
  have hAd : (A/d)^2 ≤ 1 := by simpa [A,d] using sat_normalized_bound ell h (x+y)
  have hAw : (A/w)^2 ≤ (A/d)^2 := by
    rw [div_pow,div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hd) (pow_le_pow_left₀ hd.le hdw 2)
  have hfmono := satLatitude_mono α ha m hAw hAd
  have hfbound := (satLatitude_bounds α ha m (hAw.trans hAd)).2
  have hrad : w*f (A/w)-d*f (A/d) ≤ (α/(m:ℝ))*(w-d) := by
    nlinarith [mul_le_mul_of_nonneg_left hfmono hd.le,mul_le_mul_of_nonneg_left hfbound (sub_nonneg.mpr hdw)]
  have htot := mul_le_mul_of_nonneg_right hbudget (sub_nonneg.mpr hdw)
  change d*(1-f (ell (x+y)/d)) ≤ r*(1-f (ell x/r))+s*(1-f (ell y/s))
  rw [map_add]
  change d*(1-f (A/d)) ≤ _
  dsimp only [w] at hvar'' hrad htot
  linarith

theorem satGauge_convex_unit (α β : ℝ) (ha : 0 ≤ α) (hb : 0 ≤ β) (m : ℕ) (hm : 0 < m)
    (hbudget : 2*β+α/(m:ℝ)≤1) (ell : E →ₗ[ℝ] ℝ)
    (h : ∀ x, (ell x)^2≤‖x‖^2)
    (hweighted : ∀ x, α*(ell x)^2≤β*‖x‖^2) :
    Convex ℝ {x : E | satGauge α m ell x ≤ 1} := by
  intro x hx y hy a b ha' hb' hab
  change satGauge α m ell x ≤ 1 at hx
  change satGauge α m ell y ≤ 1 at hy
  change satGauge α m ell (a • x+b • y) ≤ 1
  calc
    _ ≤ satGauge α m ell (a • x)+satGauge α m ell (b • y) :=
      satGauge_add_le α β ha hb m hm hbudget ell h hweighted _ _
    _ = a*satGauge α m ell x+b*satGauge α m ell y := by rw [satGauge_smul α m ell x a ha',satGauge_smul α m ell y b hb']
    _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left hx ha',mul_le_mul_of_nonneg_left hy hb']

end Gauge
end KiwiLean.S0006
