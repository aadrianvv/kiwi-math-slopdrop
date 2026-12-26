import KiwiLean.R406.StripShape

/-! A connected tail of scales cannot switch between two isolated
cluster values. The unbounded positive zeros distinguish the two. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

lemma ultraselect {p : ℝ → Prop} (h : ∃ᶠ r in atTop, p r) :
    ∃ u : Ultrafilter ℝ, (u : Filter ℝ) ≤ atTop ∧ ∀ᶠ r in (u : Filter ℝ), p r := by
  let v := (atTop : Filter ℝ) ⊓ 𝓟 {r | p r}
  have : NeBot v := frequently_iff_neBot.mp h
  refine ⟨Ultrafilter.of v,(Ultrafilter.of_le v).trans inf_le_left,?_⟩
  apply Eventually.filter_mono (Ultrafilter.of_le v)
  exact eventually_inf_principal.mpr (Eventually.of_forall (fun _ hx => hx))

lemma positive_tail {h : ℝ → ℝ} (cont : ContinuousOn h (Ioi 0))
    (nz : ∀ᶠ r in atTop, h r ≠ 0) (pos : ∃ᶠ r in atTop, 0 < h r) :
    ∀ᶠ r in atTop, 0 < h r := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 nz
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop R] with r rp rr
  by_contra! he
  obtain ⟨s,rs,sp⟩ := frequently_atTop.mp pos r
  have C := cont.mono (show Icc r s ⊆ Ioi 0 from fun _ ht => rp.trans_le ht.1)
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc rs C (show (0:ℝ) ∈ Icc (h r) (h s)
    from ⟨he,sp.le⟩)
  exact hR _ (rr.trans ht.1) eq

lemma Radial.frequent_zeros {g : ℂ → ℂ} (R : Radial g) :
    ∃ᶠ r : ℝ in atTop, g r = 0 := by
  obtain ⟨E,p⟩ := R.product
  have t : Tendsto (fun n => (E n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨p.summable.tendsto_atTop_zero,
      Eventually.of_forall (fun n => inv_pos.mpr (p.pos n))⟩
  have T : Tendsto E atTop atTop := by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp t
  apply (tendsto_atTop_add_const_right _ (-1) T).frequently
  apply Eventually.frequently
  refine Eventually.of_forall fun i => ?_
  have h := (p.prod (E i)).unique (hasProd_zero_of_exists_eq_zero
    ⟨i,by rw [div_self (Complex.ofReal_ne_zero.mpr (p.pos i).ne'),sub_self]⟩)
  simp only [zero_sub,div_eq_zero_iff,R.base,or_false] at h
  simpa [sub_eq_add_neg] using h

def deviation (g : ℂ → ℂ) (b r : ℝ) : ℝ :=
  log ‖value g r 1‖ - b * level g r

lemma Radial.deviation_cont {g : ℂ → ℂ} (R : Radial g) (b : ℝ) :
    ContinuousOn (deviation g b) (Ioi 0) := by
  have C : Continuous (fun r : ℝ => value g r 1) :=
    R.entire.continuous.comp (Complex.continuous_ofReal.neg.mul continuous_const)
  have nz (r : ℝ) (rp : r ∈ Ioi 0) : ‖value g r 1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (R.nonzero rp (by simp [strip,pi_pos]))
  exact (C.norm.continuousOn.log nz).sub (continuousOn_const.mul R.level_cont)

lemma Radial.deviation_limit {g P : ℂ → ℂ} (R : Radial g) (b : ℝ)
    {u : Filter ℝ} (hu : u ≤ atTop) (t : Tracks u (level g) g P) :
    Tendsto (fun r => deviation g b r / level g r) u (𝓝 ((P 1).re - b)) := by
  apply ((t 1 (by simp [strip,pi_pos])).sub_const b).congr'
  filter_upwards [(R.level_big.eventually (eventually_gt_atTop 0)).filter_mono hu] with r lp
  rw [deviation,sub_div,mul_div_cancel_right₀ _ lp.ne']

end Scaling
end KiwiLean.R406
