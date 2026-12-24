import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic
/-! Regularity of a leading amplitude is not assumed: positivity and
multiplicative Prékopa imply log concavity and thus continuity on the entire
real pin line. Moving pin levels can then be squeezed by fixed levels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology
theorem pin_amplitude_continuous {C : ℝ → ℝ} (pos : ∀ d,0<C d)
    (pl : ∀ x y u : ℝ, 0≤u → u≤1 → C x^u*C y^(1-u)≤C (u*x+(1-u)*y)) :
    ConcaveOn ℝ univ (log ∘ C) ∧ Continuous C := by
  have H : ConcaveOn ℝ univ (log ∘ C) := by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy u v hu hv hs
    have e : v=1-u := by linarith
    have p := pl x y u hu (by linarith)
    rw [← e] at p
    have h := log_le_log (mul_pos (rpow_pos_of_pos (pos x) _) (rpow_pos_of_pos (pos y) _)) p
    rw [log_mul (rpow_pos_of_pos (pos x) _).ne' (rpow_pos_of_pos (pos y) _).ne',
      log_rpow (pos x),log_rpow (pos y)] at h
    exact h
  refine ⟨H,?_⟩
  have cc : Continuous (log ∘ C) := continuousOn_univ.mp (H.continuousOn isOpen_univ)
  have he : exp ∘ (log ∘ C) = C := funext (fun x => exp_log (pos x))
  exact he ▸ continuous_exp.comp cc

theorem moving_pin_limit {ι : Type} {L : Filter ι} {F : ι → ℝ → ℝ} {C : ℝ → ℝ}
    (hc : Continuous C) (mon : ∀ᶠ i in L, Monotone (F i))
    (lim : ∀ x, Tendsto (fun i => F i x) L (𝓝 (C x))) {D : ι → ℝ} {d : ℝ}
    (pin : Tendsto D L (𝓝 d)) : Tendsto (fun i => F i (D i)) L (𝓝 (C d)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨x,hx,Lx⟩ := (hc.continuousAt.eventually (lt_mem_nhds hl)).exists_lt
    filter_upwards [mon,pin.eventually (lt_mem_nhds hx),(lim x).eventually (lt_mem_nhds Lx)]
      with i m lo a
    exact a.trans_le (m lo.le)
  · intro h hh
    obtain ⟨x,hx,Rx⟩ := (hc.continuousAt.eventually (gt_mem_nhds hh)).exists_gt
    filter_upwards [mon,pin.eventually (gt_mem_nhds hx),(lim x).eventually (gt_mem_nhds Rx)]
      with i m hi a
    exact (m hi.le).trans_lt a
#print axioms pin_amplitude_continuous
#print axioms moving_pin_limit
end KiwiLean.R007.Gaussian
