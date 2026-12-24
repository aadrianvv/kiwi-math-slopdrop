import KiwiLean.P4a.MovingVariance
import KiwiLean.P4a.MovingGuard

/-! Uniform polynomial Hölder tails on the whole log-time axis, and
a uniform exponentially small modulus failure on the integer mesh.
No regularity of an exceptional null subset of paths is assumed. -/
namespace KiwiLean.P4a.Moving
open Filter MeasureTheory ProbabilityTheory Real Set
open KiwiLean.P4b.Dyadic
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {H : ℝ}

def holderFailure (X : ℝ → Ω → ℝ) (H m u : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc m (m+1), ∃ t ∈ Icc m (m+1),
     u*|s-t|^(H/2) < |X s ω - X t ω|}

def meshFailure (X : ℝ → Ω → ℝ) (H m δ : ℝ) : Set Ω :=
  {ω | ∃ s ∈ Icc m (m+1), ∃ t ∈ Icc m (m+1),
     |s-t| ≤ δ ∧ δ^(H/4) < |X s ω - X t ω|}

theorem holder_tail (hh : 0 < H) (hu : H < 1)
    (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, cov[X s,X t;P] = corr H |s-t|)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (r : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∃ q : ℕ, r < q ∧ ∀ m u : ℝ, 0 < u →
      P.real (holderFailure X H m u) ≤ D / u^q := by
  let := hg.isProbabilityMeasure
  obtain ⟨b,q,hb,hb',he,hq,hs⟩ := P4b.Dyadic.rate hh r
  let A := (3*P4b.Dyadic.moment q)/(1-2*b^q)
  have hpos := sub_pos.mpr hs
  have ha : 0 ≤ A := div_nonneg
    (mul_nonneg (by norm_num) (moment_nonneg q)) hpos.le
  have hc' := zero_lt_one.trans_le (gauge_lower hb hb')
  refine ⟨(A+1)*(2*gauge b)^q,by positivity,q,hq,?_⟩
  intro m u h
  let c := u/(2*gauge b)
  have hcp : 0 < c := by unfold c; positivity
  have htail := (half_bound hh hu hg hc hk hb he q m).tail hb.le (moment_nonneg q) hs 1 hcp
  have ht : P.real {ω | ¬Guard 1 b c (fun x ↦ halfBlock X m x ω)} ≤ A / c^q := by
    simpa only [A,Nat.cast_one,show (2:ℝ)*1 + 1 = 3 by norm_num] using htail
  refine le_trans ?_ (ht.trans ?_)
  · refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hx] with ω hw
    rintro ⟨s,hs,t,ht,hst⟩ hgr
    have hf : Continuous (fun x ↦ halfBlock X m x ω) :=
      continuous_const.mul (hw.comp (continuous_const.add continuous_id))
    have hg' := holder hf hgr hh hb hb' he hcp.le (x := s-m) (y := t-m)
      ⟨by linarith [hs.1],by linarith [hs.2]⟩ ⟨by linarith [ht.1],by linarith [ht.2]⟩
    rw [halfBlock,halfBlock,add_sub_cancel,add_sub_cancel,sub_sub_sub_cancel_right,
      ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2),
      show gauge b*c = u/2 by unfold c; field_simp] at hg'
    linarith
  calc
    _ ≤ (A+1)/c^q := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by unfold c; rw [div_pow,div_div_eq_mul_div]

theorem mesh_modulus (hh : 0 < H) (hu : H < 1)
    (hg : IsGaussianProcess X P) (hc : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hk : ∀ s t, cov[X s,X t;P] = corr H |s-t|)
    (hx : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∃ D : ℝ, 0 < D ∧ ∀ m δ : ℝ, 0 < δ → δ ≤ 1 →
      P.real (meshFailure X H m δ) ≤ D*δ^(H/4) := by
  let := hg.isProbabilityMeasure
  obtain ⟨D,hD,q,hq,hb⟩ := holder_tail hh hu hg hc hk hx 0
  refine ⟨D,hD,?_⟩
  intro m δ hd hd'
  have hp : 0 < δ^(H/4) := by positivity
  have hp' : δ^(H/4) ≤ 1 := rpow_le_one hd.le hd' (by positivity)
  have he := hb m (δ^(H/4))⁻¹ (by positivity)
  refine le_trans (measureReal_mono ?_) (he.trans ?_)
  · rintro ω ⟨s,hs,t,ht,hst,hh'⟩
    refine ⟨s,hs,t,ht,lt_of_le_of_lt ?_ hh'⟩
    calc
      _ ≤ (δ^(H/4))⁻¹ * δ^(H/2) := mul_le_mul_of_nonneg_left
          (rpow_le_rpow (abs_nonneg _) hst (by positivity)) (by positivity)
      _ = _ := by
        rw [show H/2 = H/4+H/4 by ring,rpow_add hd,inv_mul_cancel_left₀ hp.ne']
  rw [inv_pow,div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le hp' hq.ne') hD.le

#print axioms holder_tail
#print axioms mesh_modulus
end
end KiwiLean.P4a.Moving
