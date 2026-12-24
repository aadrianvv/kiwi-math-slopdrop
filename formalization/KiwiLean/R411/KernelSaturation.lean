import KiwiLean.R411.JetSlack

/-! # Local saturation wherever the dual kernel has strict sign

For a short enough interval any integrated transition retains the
strict sign of the truncated-power test. Removing any slope excess
would contradict separation, so the signed jet must have maximal slope.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Spline

variable {F V : ℝ → ℝ} {n : ℕ} {L p q b u s δ : ℝ} {μ : StrongDual ℝ (Values L)}

theorem Transition.distance (hv : Transition V p q) (hp : p ≤ q) (m : ℕ) (hm : 0 < m)
    (L : ℝ) :
    dist (trace L (ramp m p V) (smooth_ramp hv.continuous m p).1.continuous) (truncated L m p) ≤
      dist (truncated L m q) (truncated L m p) := by
  rw [dist_eq_norm,dist_eq_norm,ContinuousMap.norm_le _ (norm_nonneg _)]
  intro t
  refine le_trans ?_ ((truncated L m q - truncated L m p).norm_coe_le_norm t)
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  change |ramp m p V t - (max ((t:ℝ)-p) 0)^m| ≤
    |(max ((t:ℝ)-q) 0)^m - (max ((t:ℝ)-p) 0)^m|
  obtain ⟨hl,hu⟩ := hv.sandwich hp hm t
  rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr (hl.trans hu))]
  linarith

theorem ramp_sign (hn : 2 ≤ n) (h : 0 < s*kernel n μ p) :
    ∃ r > p, ∀ q ∈ Ico p r, ∀ V, ∀ hv : Transition V p q,
      0 < s*μ (trace L (ramp (n-1) p V) (smooth_ramp hv.continuous (n-1) p).1.continuous) := by
  have hc : Continuous (fun f => s*μ f) := continuous_const.mul μ.continuous
  obtain ⟨ε,hε,hu⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (lt_mem_nhds (show 0 < s*μ (truncated L (n-1) p) from h)))
  obtain ⟨d,hd,hh⟩ := Metric.continuousAt_iff.mp
    ((truncated_continuous L (n-1)).continuousAt (x := p)) ε hε
  refine ⟨p+d,by linarith,?_⟩
  intro q hq V hv
  apply hu
  rw [Metric.mem_ball]
  exact (hv.distance hq.1 _ (by omega) _).trans_lt
    (hh (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hq.1,hq.2]))

theorem Support.transition (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hb : 0 ≤ b) (hp : b ≤ p) (hv : Transition V p q) (hd : 0 < δ)
    (hcap : Cap (fun t => iteratedDeriv (n-1) F t - s*δ*V t) (sigma n) L) :
    s*μ (trace L (ramp (n-1) p V) (smooth_ramp hv.continuous (n-1) p).1.continuous) ≤ 0 := by
  let R := ramp (n-1) p V
  let c := -s*δ/((n-1).factorial:ℝ)
  let G := F + fun t => c*R t
  have hc : ContDiff ℝ (n-1:ℕ) (fun t => c*R t) :=
    contDiff_const.mul (smooth_ramp hv.continuous (n-1) p).1
  have he (t : ℝ) : iteratedDeriv (n-1) G t = iteratedDeriv (n-1) F t - s*δ*V t := by
    unfold G R
    rw [iteratedDeriv_add hf.1.1.contDiffAt hc.contDiffAt,iteratedDeriv_const_mul_field,
      (smooth_ramp hv.continuous (n-1) p).2]
    unfold c
    field_simp
    ring
  have hg : Regular n L b G := by
    refine ⟨hf.1.1.add hc,?_,?_⟩
    · intro x hx y hy
      rw [he,he]
      exact hcap x hx y hy
    · intro t ht
      rw [he,he,hf.2 _ ht,hv.left t (ht.2.trans hp),hv.left b hp]
  have ho : Objective n F ≤ Objective n G := by
    unfold Objective
    rw [he,hv.left 0 (hb.trans hp),mul_zero,sub_zero]
  let r := trace L R (smooth_ramp hv.continuous (n-1) p).1.continuous
  have hu := h.lower G hg ho
  rw [show trace L G hg.smooth.continuous = trace L F hf.1.1.continuous + c • r from rfl,
    map_add,map_smul,smul_eq_mul,h.active hf] at hu
  change s*μ r ≤ 0
  have hi : 0 ≤ c*μ r := by linarith
  unfold c at hi
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hi
  apply nonpos_of_mul_nonpos_right _ hd
  linarith only [hi]

theorem local_saturation (h : Support n L b (Objective n F) μ u) (hf : Frozen n L b F)
    (hn : 2 ≤ n) (hb : 0 ≤ b) (hp : b ≤ p) (hs : |s| = 1) (hk : 0 < s*kernel n μ p) :
    ∃ r > p, ∀ q ∈ Ico p r, q ≤ L →
      excess (iteratedDeriv (n-1) F) s (sigma n) q =
      excess (iteratedDeriv (n-1) F) s (sigma n) p := by
  obtain ⟨r,hr,hu⟩ := ramp_sign hn hk
  refine ⟨r,hr,?_⟩
  intro q hq hL
  have hc : Cap (iteratedDeriv (n-1) F) (sigma n) L := hf.1.2.2
  have ht := hc.mono hs (show p ∈ Icc 0 L from ⟨hb.trans hp,hq.1.trans hL⟩)
    ⟨(hb.trans hp).trans hq.1,hL⟩ hq.1
  apply Eq.symm
  apply le_antisymm ht
  by_contra! hgap
  obtain ⟨V,δ,hv,hd,hcap⟩ := remove_slack
    ((contDiff_nat_iff_iteratedDeriv.mp hf.1.1).1 _ le_rfl) hc hs (hb.trans hp) hL hq.1 hgap
  exact (hu q hq V hv).not_ge (h.transition hf hb hp hv hd hcap)

#print axioms local_saturation
end KiwiLean.R411.Collar
