import KiwiLean.P5a.LaunchStrip
import KiwiLean.P5a.LaunchTower

namespace KiwiLean.P5a.Crossing.Dual.Launch
open MeasureTheory ProbabilityTheory Filter Set Local
open scoped ENNReal

noncomputable section
set_option maxHeartbeats 1000000

variable {R : ℝ} {N i j k m n : ℕ} {ω : Tape} {s : State} {p : Proposal}
  {π : Measure Proposal} [IsProbabilityMeasure π] {E : Set Tape} {f : ℝ → ℝ}

open scoped Classical

variable {u : ℕ} {d : Bool} {b τ : ℝ}

theorem wide_meas (τ : ℝ) : MeasurableSet (wide τ) :=
  (measurableSet_le measurable_const measurable_fst).inter
    (measurableSet_le measurable_const measurable_snd)

theorem wide_mass (hp : ∀ᵐ p ∂π, live p) :
    ∃ τ : ℝ, 0 < τ ∧ 0 < π.real (wide τ) := by
  by_contra! h
  have he (n : ℕ) : ∀ᵐ p ∂π, p ∉ wide ((n+1:ℝ)⁻¹) := by
    apply measure_eq_zero_iff_ae_notMem.mp
    have hu := le_antisymm (h (n+1:ℝ)⁻¹ (by positivity)) measureReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp hu).resolve_right (measure_ne_top π _)
  obtain ⟨p,hp',hn⟩ := (hp.and (ae_all_iff.mpr he)).exists
  have hpos := lt_min hp'.1 hp'.2
  obtain ⟨n,hs⟩ := exists_nat_gt (min p.1 p.2)⁻¹
  have H : (n+1:ℝ)⁻¹ ≤ min p.1 p.2 :=
    (inv_le_comm₀ (by positivity) hpos).mpr (by linarith)
  exact hn n (le_min_iff.mp H)

theorem state_drop (hr : 0 < R) (hw : width R s) (hp : live p)
    (hb : 0 ≤ b) (hτ : 0 < τ) (hu : remain s ≤ u+1) (d : Bool) :
    (∫ t, fund R b τ u d (evolve R s p t) ∂unitLaw) ≤
      fund R b τ u d s -
        (if drawing R b u d s then (wide τ).indicator (fun _ => τ^2/2) p else 0) := by
  rcases hu.eq_or_lt with he|hl
  · have ha : active s := by
      by_cases h : live s.2.1
      · exact Or.inl h
      · rw [remain,ite_eq_right h] at he
        exact Or.inr (by omega)
    have hleft : left s = u := Nat.succ.inj ((left_remain ha).symm.trans he)
    have he' : (sk R s).1 + (sk R s).2 = 2*R := by
      unfold sk
      split
      · exact hw (by assumption)
      · simp [two_mul]
    simp only [evolve,ite_eq_left ha,hleft]
    refine (launch_pay (obs_live _ hp) (sk_live s hr) he' hb hτ u d).trans ?_
    rw [fund,ite_eq_left he]
    apply sub_le_sub_left
    split
    next h =>
      rw [obs,ite_eq_right h.2.1]
      by_cases hp' : p ∈ wide τ <;> simp [h.2.2,hp']
    next => split <;> positivity
  · have hzero (t : ℝ) : fund R b τ u d (evolve R s p t) = 0 := by
      exact ite_eq_right ((remain_step R s p t).trans_lt hl).ne
    simp_rw [hzero]
    simp [fund,drawing,hl.ne]

theorem event_step_bounded (π : Measure Proposal) [IsProbabilityMeasure π] (R : ℝ) (N : ℕ)
    (hE : Early i E) {g : State → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 < C) (hb : ∀ s, ‖g s‖ ≤ C) :
    (∫ ω, E.indicator (fun x => g (path R N (i+1) x)) ω ∂source π) =
    ∫ ω, E.indicator (fun x => ∫ p, ∫ t, g (evolve R (path R N i x) p t)
      ∂unitLaw ∂π) ω ∂source π := by
  have H := event_step π R N hE (hg.div_const C) (fun s => by
    rw [norm_div,Real.norm_of_nonneg hC.le]
    exact (div_le_one hC).mpr (hb s))
  have hs (f : Tape → ℝ) (ω : Tape) :
      E.indicator (fun x => f x / C) ω = E.indicator f ω / C := by
    by_cases hw : ω ∈ E <;> simp [hw]
  simp_rw [integral_div,hs,integral_div] at H
  exact (div_left_inj' hC.ne').mp H

/-- After averaging the fresh pair, each strip launch pays the
same strictly positive drop. -/
theorem state_drift (hr : 0 < R) (hp : ∀ᵐ p ∂π, live p)
    (hb : 0 ≤ b) (hτ : 0 < τ) (hw : width R s)
    (hu : remain s ≤ u+1) (d : Bool) :
    (∫ p, ∫ t, fund R b τ u d (evolve R s p t) ∂unitLaw ∂π) ≤
      fund R b τ u d s - (if drawing R b u d s then π.real (wide τ) * (τ^2/2) else 0) := by
  let G (p : Proposal) := if drawing R b u d s then (wide τ).indicator
    (fun _ => τ^2/2) p else 0
  have hi : Integrable G π := by
    by_cases h : drawing R b u d s
    · simp only [G,ite_eq_left h]
      exact (integrable_const _).indicator (wide_meas τ)
    · simp [G,h]
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ =>
    integral_nonneg fun _ => (fund_bounds hr hb τ u d _).1)
    ((integrable_const _).sub hi) (hp.mono fun _ h => state_drop hr hw h hb hτ hu d)).trans_eq ?_
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hi]
  by_cases h : drawing R b u d s
  · simp [G,h,integral_indicator_const _ (wide_meas τ),smul_eq_mul]
  · simp [G,h]

end
end KiwiLean.P5a.Crossing.Dual.Launch