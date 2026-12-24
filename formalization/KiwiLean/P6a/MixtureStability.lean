module

public import KiwiLean.P6a.Scalar

/-! Uniform rigidity for the entropy inequality for mixtures. We first
establish rigidity for two atoms, using compactness away from the pole at
zero. A linear perturbation of the entropy transfers this to arbitrary
finite laws with a tolerance independent of the number of atoms. -/
@[expose] public section

namespace KiwiLean.P6a.Scalar.Profile
open Set Real Finset

variable {h : ℝ → ℝ} {p ε : ℝ}

private lemma max_mem {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) : b - t^2*(b-a) ∈ Ioc (0:ℝ) 1 := by
  constructor
  · linarith only [ha,
      mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht' (n := 2)) (sub_nonneg.mpr hab)]
  · exact (sub_le_self _ (mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hab))).trans hb

/-- Under the two exact bounds, strictness rules out any shortfall in the mean. -/
private lemma two_exact (H : Profile h) (hp : p ∈ Ioc (0:ℝ) 1) {a b t : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (he : t*h a + (1-t)*h b ≤ h p) (hm : b - t^2*(b-a) ≤ p) :
    p ≤ t*a + (1-t)*b := by
  have eq := hm.eq_or_lt.resolve_right fun hl =>
    (H.strictAnti (max_mem ha hab hb ht ht') hp hl).not_ge ((H.two a b t ha hab hb ht ht').trans he)
  rcases hab.eq_or_lt with rfl | hab
  · linarith only [eq]
  rcases ht.eq_or_lt with rfl | ht
  · linarith only [eq]
  rcases ht'.eq_or_lt with rfl | ht'
  · linarith only [eq]
  have hl := H.two_strict a b t ha hab hb ht ht'
  rw [eq] at hl
  exact (hl.not_ge he).elim

/-- Uniform two-atom estimate when the smaller atom stays away from zero. -/
private lemma bounded_two (H : Profile h) (hp : p ∈ Ioc (0:ℝ) 1)
    (he : 0 < ε) {d : ℝ} (hd : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b t : ℝ, d ≤ a → a ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
      t*h a + (1-t)*h b ≤ h p + η → b - t^2*(b-a) ≤ p + η → p ≤ t*a + (1-t)*b + ε := by
  let S := (Icc d 1 ×ˢ (Icc d 1 ×ˢ Icc (0:ℝ) 1)) ∩
    {r : ℝ × ℝ × ℝ | r.1 ≤ r.2.1} ∩
    {r : ℝ × ℝ × ℝ | r.2.2*r.1 + (1-r.2.2)*r.2.1 ≤ p-ε}
  have compact : IsCompact S := by
    refine ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le ?_ ?_)).inter_right (isClosed_le ?_ ?_) <;> fun_prop
  let gap (r : ℝ × ℝ × ℝ) :=
    max (r.2.2*h r.1 + (1-r.2.2)*h r.2.1 - h p)
      (r.2.1 - r.2.2^2*(r.2.1-r.1) - p)
  have hc : ContinuousOn gap S := by
    have h₁ : ContinuousOn (fun r : ℝ × ℝ × ℝ => h r.1) S :=
      H.continuous.comp' (by fun_prop) fun _ hr => ⟨hd.trans_le hr.1.1.1.1, hr.1.1.1.2⟩
    have h₂ : ContinuousOn (fun r : ℝ × ℝ × ℝ => h r.2.1) S :=
      H.continuous.comp' (by fun_prop) fun _ hr => ⟨hd.trans_le hr.1.1.2.1.1, hr.1.1.2.1.2⟩
    unfold gap
    refine ContinuousOn.sup (((ContinuousOn.mul ?_ h₁).add (ContinuousOn.mul ?_ h₂)).sub ?_) ?_ <;> fun_prop
  have pos : ∀ r ∈ S, 0 < gap r := by
    rintro ⟨a,b,t⟩ ⟨⟨⟨⟨ha,_⟩,⟨_,hb⟩,ht,ht'⟩,hab⟩,hm⟩
    change a ≤ b at hab
    change t*a + (1-t)*b ≤ p-ε at hm
    by_contra! hle
    obtain ⟨he',hm'⟩ := max_le_iff.mp hle
    have hlow := H.two_exact hp (hd.trans_le ha) hab hb ht ht'
      (sub_nonpos.mp he') (sub_nonpos.mp hm')
    linarith only [hlow, hm, he]
  obtain ⟨η,hη,hlow⟩ : ∃ η : ℝ, 0 < η ∧ ∀ r ∈ S, η < gap r := by
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx,hmin⟩ := compact.exists_isMinOn hS hc
      exact ⟨gap x/2, half_pos (pos x hx), fun _ hy => (half_lt_self (pos x hx)).trans_le (hmin hy)⟩
    · exact ⟨1, one_pos, fun x hx => (hS ⟨x,hx⟩).elim⟩
  refine ⟨η,hη,?_⟩
  intro a b t ha hab hb ht ht' hh hm
  by_contra! hlt
  have hmem : (a,b,t) ∈ S :=
    ⟨⟨⟨⟨ha,hab.trans hb⟩,⟨ha.trans hab,hb⟩,ht,ht'⟩,hab⟩,
      show t*a + (1-t)*b ≤ p-ε by linarith only [hlt]⟩
  exact (hlow _ hmem).not_ge (max_le (sub_le_iff_le_add'.mpr hh) (sub_le_iff_le_add'.mpr hm))

private lemma nonneg_of_mem (H : Profile h) {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) : 0 ≤ h a :=
  (neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2)).trans (H.log_lower ha)

private lemma mean_nonneg {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ t*a + (1-t)*b :=
  add_nonneg (mul_nonneg ht ha.le) (mul_nonneg (sub_nonneg.mpr ht') (ha.le.trans hab))

/-- If the mean falls short of p by ε, then the smaller atom must have
weight at least ε/2. The entropy bound then keeps this atom away from zero. -/
private lemma two_stable (H : Profile h) (hp : p ∈ Ioc (0:ℝ) 1) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ a b t : ℝ, 0 < a → a ≤ b → b ≤ 1 → 0 ≤ t → t ≤ 1 →
      t*h a + (1-t)*h b ≤ h p + η → b - t^2*(b-a) ≤ p + η → p ≤ t*a + (1-t)*b + ε := by
  rcases le_or_gt p ε with hpe | hpe
  · exact ⟨1,one_pos,fun _ _ _ ha hab _ ht ht' _ _ =>
      hpe.trans (le_add_of_nonneg_left (mean_nonneg ha hab ht ht'))⟩
  have hr : p-ε/2 ∈ Ioc (0:ℝ) 1 := ⟨by linarith, by linarith only [hp.2,he]⟩
  have hgap := H.strictAnti hr hp (by linarith)
  let d := exp (-((h p + 1)/(ε/2)))
  obtain ⟨η,hη,hstable⟩ := H.bounded_two hp he (show 0 < d from exp_pos _)
  let δ := min η (min 1 ((h (p-ε/2)-h p)/2))
  have hδ : 0 < δ := lt_min hη (lt_min one_pos (half_pos (sub_pos.mpr hgap)))
  have hδη : δ ≤ η := min_le_left _ _
  have hδ₁ : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₂ : δ ≤ (h (p-ε/2)-h p)/2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro a b t ha hab hb ht ht' hh hm
  by_contra! hlt
  have hmax : p-ε/2 < b-t^2*(b-a) := by
    by_contra! hle
    have := (H.anti (max_mem ha hab hb ht ht') hr hle).trans (H.two a b t ha hab hb ht ht')
    linarith only [this,hh,hgap,hδ₂]
  have hweight : ε/2 ≤ t := by
    linarith only [hmax,hlt,mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hab),
      mul_le_of_le_one_right ht (show b-a ≤ 1 by linarith only [ha,hb])]
  have hlog : ε/2 * (-log a) ≤ h p + 1 := by
    have ha' : a ∈ Ioc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
    have hb' : b ∈ Ioc (0:ℝ) 1 := ⟨ha.trans_le hab,hb⟩
    calc
      _ ≤ ε/2 * h a := mul_le_mul_of_nonneg_left (H.log_lower ha') (half_pos he).le
      _ ≤ t * h a := mul_le_mul_of_nonneg_right hweight (H.nonneg_of_mem ha')
      _ ≤ t*h a + (1-t)*h b :=
        le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht') (H.nonneg_of_mem hb'))
      _ ≤ _ := hh.trans (add_le_add_right hδ₁ _)
  have hda : d ≤ a := by
    have hdiv : -log a ≤ (h p + 1)/(ε/2) := (le_div_iff₀ (half_pos he)).mpr (by
      rwa [mul_comm])
    exact (exp_le_exp.mpr (show -((h p + 1)/(ε/2)) ≤ log a by linarith only [hdiv])).trans_eq (exp_log ha)
  exact hlt.not_ge (hstable a b t hda hab hb ht ht' (hh.trans (add_le_add_right hδη _))
    (hm.trans (add_le_add_right hδη _)))

/-- The tolerances are uniform over all finite supports. Preserve the
average of h(x) + ρx in the reduction to two atoms. If the original
mean were below p - ε, the two-atom estimate would force a decrease
in entropy of at least ρε/2, contradicting continuity at p. -/
theorem mixture_stability_finset (H : Profile h) (hp : 0 < p) (hp' : p < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {I : Type*} (s : Finset I) (w x : I → ℝ),
      (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i = 1) → (∀ i ∈ s, x i ∈ Ioc (0:ℝ) 1) →
      (∑ i ∈ s, w i * h (x i)) ≤ h p + δ →
      (∑ i ∈ s, ∑ j ∈ s, w i * w j * max (x i) (x j)) ≤ p + δ →
      p ≤ (∑ i ∈ s, w i * x i) + ε := by
  have hp₁ : p ∈ Ioc (0:ℝ) 1 := ⟨hp,hp'.le⟩
  obtain ⟨η,hη,hstable⟩ := H.two_stable hp₁ (half_pos he)
  let ρ := η/2
  have hρ : 0 < ρ := half_pos hη
  let α := ρ*ε/4
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨d,hd,hcont⟩ := Metric.continuousWithinAt_iff.mp (H.continuous p hp₁) α hα
  let δ := min (d/2) (min ρ α)
  have hδ : 0 < δ := lt_min (half_pos hd) (lt_min hρ hα)
  have hδd : δ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hδρ : δ ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hδα : δ ≤ α := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,?_⟩
  intro I s w x hw hs hx hh hm
  by_contra! hshort
  obtain ⟨a,b,t,ha,hab,hb,ht,ht',heq,hM⟩ :=
    Mixture.reduce_to_two (fun y => h y + ρ*y) s x w hx hw hs
  have hM' := hM.trans hm
  have hsum : ∑ i ∈ s, w i * (ρ*x i) = ρ * ∑ i ∈ s, w i * x i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [mul_add, sum_add_distrib, hsum] at heq
  have hcost : t*h a + (1-t)*h b + ρ*(t*a+(1-t)*b) ≤ h p + δ + ρ*(p-ε) := by
    linarith only [heq,hh,mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr hshort.le) hρ.le]
  have hmean : p ≤ t*a + (1-t)*b + ε/2 := by
    refine hstable a b t ha hab hb ht ht' ?_ (hM'.trans (add_le_add_right
      (hδρ.trans (half_lt_self hη).le) _))
    have hbound := mul_le_of_le_one_right hρ.le (show p-ε ≤ 1 by linarith only [he,hp'])
    have hpos := mul_nonneg hρ.le (mean_nonneg ha hab ht ht')
    linarith only [hcost,hbound,hpos,hδρ,show ρ = η/2 from rfl]
  have hlow : h p - α < h (b-t^2*(b-a)) := by
    have hmem := max_mem ha hab hb ht ht'
    rcases le_total (b-t^2*(b-a)) p with hle | hge
    · exact (sub_lt_self _ hα).trans_le (H.anti hmem hp₁ hle)
    have hdist : dist (b-t^2*(b-a)) p < d := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
      linarith only [hM',hδd]
    have hclose := hcont hmem hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith only [hclose.1]
  linarith only [H.two a b t ha hab hb ht ht', hcost, hlow, hδα,
    show α = ρ*ε/4 from rfl, mul_le_mul_of_nonneg_left hmean hρ.le]

/-- Uniform stability of the scalar inequality for finite probability laws. -/
theorem mixture_stability (H : Profile h) (hp : 0 < p) (hp' : p < 1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {I : Type*} [Fintype I] (w x : I → ℝ),
      (∀ i, 0 ≤ w i) → (∑ i, w i = 1) → (∀ i, x i ∈ Ioc (0:ℝ) 1) →
      (∑ i, w i * h (x i)) ≤ h p + δ →
      (∑ i, ∑ j, w i * w j * max (x i) (x j)) ≤ p + δ →
      p ≤ (∑ i, w i * x i) + ε := by
  obtain ⟨δ,hδ,hstable⟩ := H.mixture_stability_finset hp hp' he
  refine ⟨δ,hδ,?_⟩
  intro I _ w x hw hs hx
  exact hstable univ w x (fun i _ => hw i) hs (fun i _ => hx i)

end KiwiLean.P6a.Scalar.Profile
