import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! One-dimensional Prékopa–Leindler by quantile interpolation. The CDF
inverses need only exist locally. The compact transport inequality uses
the ordinary mean value theorem; exhaustion gives the full-line result. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

private theorem quantile {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    0 < (∫ x in a..b, f x) ∧ ∃ q : ℝ → ℝ, q 0 = a ∧ q 1 = b ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt q ((∫ x in a..b, f x) / f (q t)) t := by
  let F : ℝ → ℝ := fun y ↦ ∫ x in a..y, f x
  have hd (x) : HasStrictDerivAt F (f x) x := hf.integral_hasStrictDerivAt a x
  have hm : StrictMono F := strictMono_of_deriv_pos fun x ↦ by
    rw [(hd x).hasDerivAt.deriv]
    exact hp x
  have hc : Continuous F := continuous_iff_continuousAt.2 fun x ↦ (hd x).hasDerivAt.continuousAt
  have h0 : F a = 0 := by simp [F]
  have h1 : 0 < F b := by simpa only [h0] using hm hab
  have hinv := Function.leftInverse_invFun hm.injective
  let q := fun t : ℝ ↦ Function.invFun F (t * F b)
  refine ⟨h1,q,?_,?_,?_⟩
  · change Function.invFun F (0 * F b) = a
    rw [zero_mul,← h0]
    exact hinv a
  · simpa only [q,one_mul] using hinv b
  intro t ht
  have hs : t * F b ∈ Icc (F a) (F b) := by
    rw [h0]
    exact ⟨mul_nonneg ht.1 h1.le,mul_le_of_le_one_left h1.le ht.2⟩
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hab.le hc.continuousOn hs
  have hq : F (q t) = t * F b := Function.invFun_eq ⟨x,hx⟩
  have hq' := ((hd (q t)).to_local_left_inverse (hp _).ne'
    (g := Function.invFun F) (Eventually.of_forall hinv)).hasDerivAt
  have ht' : HasDerivAt (fun z : ℝ ↦ z * F b) (F b) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const (F b)
  rw [div_eq_mul_inv, mul_comm]
  exact hq'.comp_of_eq t ht' hq

theorem prekopa_interval {a b u v : ℝ} (hab : a < b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u+v = 1) {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hf₀ : ∀ x, 0 < f x) (hg₀ : ∀ y, 0 < g y)
    (hfg : ∀ x y, f x ^ u * g y ^ v ≤ h (u*x + v*y)) :
    (∫ x in a..b, f x) ^ u * (∫ y in a..b, g y) ^ v ≤ ∫ z in a..b, h z := by
  obtain ⟨hF,q,hq₀,hq₁,hq⟩ := quantile hab hf hf₀
  obtain ⟨hG,r,hr₀,hr₁,hr⟩ := quantile hab hg hg₀
  let F := ∫ x in a..b, f x
  let G := ∫ x in a..b, g x
  let m := fun t ↦ u*q t + v*r t
  let w := fun t ↦ u*(F / f (q t)) + v*(G / g (r t))
  let H := fun t ↦ ∫ z in a..m t, h z
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (h (m t) * w t) t := by
    have hm : HasDerivAt m (w t) t :=
      ((hq t ht).const_mul u).add ((hr t ht).const_mul v)
    exact (hh.integral_hasStrictDerivAt a (m t)).hasDerivAt.comp t hm
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope H (fun x ↦ h (m x) * w x)
    zero_lt_one (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
  have hs : H 1 = ∫ z in a..b, h z := by
    simp only [H,m,hq₁,hr₁,← add_mul,huv,one_mul]
  have hz : H 0 = 0 := by
    simp only [H,m,hq₀,hr₀,← add_mul,huv,one_mul,intervalIntegral.integral_same]
  rw [hs,hz,sub_zero,sub_zero,div_one] at he
  have hf' := hf₀ (q t)
  have hg' := hg₀ (r t)
  have ha : 0 < F / f (q t) := div_pos hF hf'
  have hb : 0 < G / g (r t) := div_pos hG hg'
  calc
    _ = (f (q t) ^ u * g (r t) ^ v) *
        ((F / f (q t)) ^ u * (G / g (r t)) ^ v) := by
      rw [mul_mul_mul_comm,← Real.mul_rpow hf'.le ha.le,← Real.mul_rpow hg'.le hb.le,
        mul_div_cancel₀ _ hf'.ne',mul_div_cancel₀ _ hg'.ne']
    _ ≤ h (m t) * w t := mul_le_mul (hfg _ _)
      (Real.geom_mean_le_arith_mean2_weighted hu hv ha.le hb.le huv)
      (by positivity) (le_trans (by positivity) (hfg _ _))
    _ = _ := he

theorem prekopa_real {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1)
    {f g h : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hh : Continuous h) (hf₀ : ∀ x, 0 < f x) (hg₀ : ∀ y, 0 < g y)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hfg : ∀ x y, f x ^ u * g y ^ v ≤ h (u*x + v*y)) :
    (∫ x, f x) ^ u * (∫ y, g y) ^ v ≤ ∫ z, h z := by
  have hi {p : ℝ → ℝ} (hp : Integrable p) :
      Tendsto (fun b : ℝ ↦ ∫ x in -b..b, p x) atTop (𝓝 (∫ x, p x)) :=
    intervalIntegral_tendsto_integral hp tendsto_neg_atTop_atBot tendsto_id
  apply le_of_tendsto_of_tendsto
    (((hi hfi).rpow_const (.inr hu)).mul ((hi hgi).rpow_const (.inr hv))) (hi hhi)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  exact prekopa_interval (by linarith : -b < b) hu hv huv hf hg hh hf₀ hg₀ hfg

#print axioms prekopa_interval
#print axioms prekopa_real
end
end KiwiLean.P4b.Gauss
