import S0004FibreData
import KiwiLean.ThirdParty.HoBrunnMinkowski.PrekopaLeindler
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Quasiconvex

/-! Convert the already-vendored Ho sum-form Prékopa–Leindler into the usual
normalized barycentric version for the *two actual extreme-height coordinates*.
No alternate upstream library is needed. The dilation Jacobians exactly cancel
the published Ho prefactor. -/
namespace KiwiLean.S0004
open Set Filter MeasureTheory
open scoped ENNReal Pointwise Topology
noncomputable section

lemma lintegral_endpoint_dilate (f : EndpointPlane → ℝ≥0∞) (hf : Measurable f) {c:ℝ} (hc : 0<c) :
    (∫⁻ x : EndpointPlane, f (c⁻¹ • x)) = ENNReal.ofReal (c^2) * ∫⁻ x, f x := by
  rw [← lintegral_map hf (measurable_const_smul _),Measure.map_addHaar_smul volume (inv_ne_zero hc.ne'),
    lintegral_smul_measure,smul_eq_mul,Module.finrank_fin_fun,inv_pow,inv_inv,abs_of_nonneg (sq_nonneg c)]

/-- The factor on the left of the Ho theorem is canceled by the two true
area Jacobians; the functions may vanish or take the value infinity. -/
theorem endpoint_prekopa {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫⁻ x, f x)^a * (∫⁻ x, g x)^b ≤ ∫⁻ x, h x := by
  have h1 : b<1 := by linarith
  have ha' : 1-b=a := by linarith
  let F (x : EndpointPlane) := f (a⁻¹ • x)
  let G (x : EndpointPlane) := g (b⁻¹ • x)
  have hp : KiwiLean.ThirdParty.HoBrunnMinkowski.PLConditions 2 b F G h := by
    refine ⟨hb,h1,hf.comp (measurable_const_smul _),hg.comp (measurable_const_smul _),hh,fun x y => ?_⟩
    simpa [F,G,ha',smul_inv_smul₀ ha.ne',smul_inv_smul₀ hb.ne'] using H (a⁻¹ • x) (b⁻¹ • y)
  have hp' := KiwiLean.ThirdParty.HoBrunnMinkowski.prekopa_leindler (d:=1) hp
  simp only [Nat.cast_one] at hp'
  change ENNReal.ofReal (((1-b)^((1+1)*(1-b)) * b^((1+1)*b))⁻¹) * (∫⁻ x, f (a⁻¹ • x))^(1-b) *
    (∫⁻ x, g (b⁻¹ • x))^b ≤ ∫⁻ x, h x at hp'
  rw [ha',show (1+1:ℝ)=2 by norm_num,lintegral_endpoint_dilate f hf ha,lintegral_endpoint_dilate g hg hb,
    ENNReal.mul_rpow_of_nonneg _ _ ha.le,ENNReal.mul_rpow_of_nonneg _ _ hb.le,
    ENNReal.ofReal_rpow_of_pos (pow_pos ha 2),ENNReal.ofReal_rpow_of_pos (pow_pos hb 2)] at hp'
  have ap : (a^2)^a = a^(2*a) := (Real.rpow_natCast_mul ha.le 2 a).symm
  have bp : (b^2)^b = b^(2*b) := (Real.rpow_natCast_mul hb.le 2 b).symm
  rw [ap,bp] at hp'
  let A := a^(2*a)
  let B := b^(2*b)
  have hpA : 0<A := Real.rpow_pos_of_pos ha _
  have hpB : 0<B := Real.rpow_pos_of_pos hb _
  have cancel : ENNReal.ofReal ((A*B)⁻¹) * ENNReal.ofReal A * ENNReal.ofReal B = 1 := by
    rw [mul_assoc,← ENNReal.ofReal_mul hpA.le,← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hpA hpB).le),
      inv_mul_cancel₀ (mul_pos hpA hpB).ne',ENNReal.ofReal_one]
  refine le_trans (le_of_eq ?_) hp'
  calc
    _ = (ENNReal.ofReal ((A*B)⁻¹)*ENNReal.ofReal A*ENNReal.ofReal B) * ((∫⁻ x, f x)^a*(∫⁻ x, g x)^b) := by rw [cancel,one_mul]
    _ = _ := by dsimp only [A,B]; ac_rfl

/-- Real-valued normalized version, using measurability and finiteness of the
actual compactly supported rectangle profiles. -/
theorem endpoint_prekopa_real {a b : ℝ} (ha : 0<a) (hb : 0<b) (hab : a+b=1)
    (f g h : EndpointPlane → ℝ) (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (fn : ∀x,0≤f x) (gn : ∀x,0≤g x) (hn : ∀x,0≤h x)
    (H : ∀ x y, f x^a * g y^b ≤ h (a • x+b • y)) :
    (∫ x, f x)^a * (∫ x, g x)^b ≤ ∫ x, h x := by
  have HP := endpoint_prekopa ha hb hab (fun x => ENNReal.ofReal (f x)) (fun x => ENNReal.ofReal (g x))
    (fun x => ENNReal.ofReal (h x)) hf.ennreal_ofReal hg.ennreal_ofReal hh.ennreal_ofReal (by
      intro x y
      rw [ENNReal.ofReal_rpow_of_nonneg (fn x) ha.le,ENNReal.ofReal_rpow_of_nonneg (gn y) hb.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (fn x) a)]
      exact ENNReal.ofReal_le_ofReal (H x y))
  rw [←ofReal_integral_eq_lintegral_ofReal fi (.of_forall fn),←ofReal_integral_eq_lintegral_ofReal gi (.of_forall gn),
    ←ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fn) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg gn) hb.le,←ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fn) _)] at HP
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp HP

/-- Convex superlevels of the normalized, physical two-coordinate integral. -/
theorem quasiconcave_endpoint_integral (D : Set ℝ) (hD : Convex ℝ D) (f : ℝ → EndpointPlane → ℝ)
    (hm : ∀t∈D,Measurable (f t)) (hi : ∀t∈D,Integrable (f t)) (hn : ∀t∈D,∀x,0≤f t x)
    (hc : ∀t∈D, ∀u∈D, ∀a b:ℝ, 0<a → 0<b → a+b=1 → ∀x y,
      f t x ^ a * f u y ^ b ≤ f (a*t+b*u) (a • x+b • y)) :
    QuasiconcaveOn ℝ D (fun t => ∫ x, f t x) := by
  intro r t ht u hu a b ha hb hab
  have htu : a*t+b*u ∈ D := hD ht.1 hu.1 ha hb hab
  refine ⟨htu,?_⟩
  change r ≤ ∫ x, f (a*t+b*u) x
  rcases ha.eq_or_lt with he | ha
  · have hb1 : b=1 := by linarith
    simpa [←he,hb1] using hu.2
  rcases hb.eq_or_lt with he | hb
  · have ha1 : a=1 := by linarith
    simpa [←he,ha1] using ht.2
  by_cases hr : 0<r
  · have hp := endpoint_prekopa_real ha hb hab (f t) (f u) (f (a*t+b*u)) (hm t ht.1) (hm u hu.1) (hm _ htu)
      (hi t ht.1) (hi u hu.1) (hi _ htu) (hn t ht.1) (hn u hu.1) (hn _ htu) (hc t ht.1 u hu.1 a b ha hb hab)
    have hp' := mul_le_mul (Real.rpow_le_rpow hr.le ht.2 ha.le) (Real.rpow_le_rpow hr.le hu.2 hb.le)
      (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (integral_nonneg (hn t ht.1)) _)
    rw [←Real.rpow_add hr,hab,Real.rpow_one] at hp'
    exact hp'.trans hp
  · exact (le_of_not_gt hr).trans (integral_nonneg (hn _ htu))

#print axioms quasiconcave_endpoint_integral
end
end KiwiLean.S0004
