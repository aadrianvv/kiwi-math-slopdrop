import KiwiLean.P4a.PerronProjection
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A normalized rank-one projector and the two real-time
eigenrelations, obtained from the exponential asymptotic alone. -/
namespace KiwiLean.P4a.Perron
open MeasureTheory Set Real Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {T : ℝ → Op μ} {g f : V μ} {θ δ K : ℝ}

def rescaled (T : ℝ → Op μ) (θ s : ℝ) : Op μ := exp (θ*s) • T s

def rank (f g : V μ) : Op μ := (innerSL ℝ g).smulRight f

theorem Flow.rescaled_add (h : Flow T) (θ : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : V μ) :
    rescaled T θ (s+t) x = rescaled T θ s (rescaled T θ t x) := by
  simp only [rescaled,_root_.smul_apply,h.apply_add hs ht,map_smul,smul_smul,mul_add,exp_add]
  rw [mul_comm]

structure Asymptotic (T : ℝ → Op μ) (θ δ K : ℝ) (f g : V μ) : Prop where
  rate : 0 ≤ θ
  decay : 0 < δ
  bound : 0 < K
  f_pos : ∀ᵐ w ∂μ, 0 < f w
  g_pos : ∀ᵐ w ∂μ, 0 < g w
  cross : ⟪g,f⟫ = 1
  approx : ∀ s : ℝ, 0 < s → ∀ x : V μ,
    ‖rescaled T θ s x - rank f g x‖ ≤ K * ‖x‖ * exp (-δ*s)

theorem Flow.asymptotic (h : Flow T) :
    ∃ (θ δ K : ℝ) (f g : V μ), Asymptotic T θ δ K f g := by
  obtain ⟨θ,δ,K,f,g,hθ,hδ,hK,hf,hg,hc,he⟩ := h.projection
  refine ⟨θ,δ,K,f,⟪g,f⟫⁻¹ • g,hθ,hδ,hK,hf,?_,?_,?_⟩
  · filter_upwards [hg,Lp.coeFn_smul ⟪g,f⟫⁻¹ g] with w hw hw'
    rw [hw',Pi.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr hc) hw
  · rw [real_inner_smul_left,inv_mul_cancel₀ hc.ne']
  intro s hs x
  change ‖exp (θ*s) • T s x - ⟪⟪g,f⟫⁻¹ • g,x⟫ • f‖ ≤ _
  rw [real_inner_smul_left,← div_eq_inv_mul]
  exact he s hs x

theorem Asymptotic.limit (a : Asymptotic T θ δ K f g) (x : V μ) :
    Tendsto (fun s ↦ rescaled T θ s x) atTop (𝓝 (rank f g x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl : Tendsto (fun s : ℝ ↦ K * ‖x‖ * exp (-δ*s)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply,id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr a.decay))).const_mul (K * ‖x‖)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun s hs ↦ a.approx s hs x) hl

theorem Asymptotic.left (a : Asymptotic T θ δ K f g) (h : Flow T)
    {s : ℝ} (hs : 0 < s) (x : V μ) :
    ⟪g,T s x⟫ = exp (-θ*s) * ⟪g,x⟫ := by
  have ha := a.limit (rescaled T θ s x)
  have hb : Tendsto (fun u ↦ rescaled T θ u (rescaled T θ s x)) atTop (𝓝 (rank f g x)) :=
    ((a.limit x).comp (tendsto_atTop_add_const_right atTop s tendsto_id)).congr'
      ((eventually_gt_atTop 0).mono fun _ hu ↦ h.rescaled_add θ hu hs x)
  have he : ⟪g,rescaled T θ s x⟫ • f = ⟪g,x⟫ • f := tendsto_nhds_unique ha hb
  have hn : f ≠ 0 := by
    intro hz
    have hc := a.cross
    rw [hz,inner_zero_right] at hc
    exact zero_ne_one hc
  have hm := smul_left_injective ℝ hn he
  rw [rescaled,_root_.smul_apply,real_inner_smul_right] at hm
  rw [neg_mul,exp_neg,← hm,inv_mul_cancel_left₀ (exp_ne_zero _)]

#print axioms Flow.asymptotic
#print axioms Asymptotic.left
end
end KiwiLean.P4a.Perron
