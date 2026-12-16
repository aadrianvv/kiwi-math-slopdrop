import KiwiLean.R398.StopSignal

/-!
# Integrating the two kinds of stop

The unexceptional angular stop asks for a geometric loss estimate only.
On the exceptional set both observables are bounded by one, including
configurations with an empty terminal core.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

def Local (U : Set Site) (Z : Config → State) : Prop :=
  ∀ ω ν : Config, (∀ x ∈ U, ω x = ν x) → Z ω = Z ν

def Captures (U : Set Site) (Z : Config → State) (ε δ e : ℝ) : Prop :=
  ∃ E : Set Config, MeasurableSet E ∧ (siteLaw critical).real E ≤ e ∧
    ∀ ω ∉ E, LongStop U (Z ω) ω ∨ TipStop U ε δ (Z ω) ω

theorem discount_le {U : Set Site} (fin : U.Finite) {s : ℂ} (line : s.re = 1) (ω : Config) :
    ‖discount U s ω‖ ≤ 1 := by
  rw [discount]
  split
  next p => exact decay_le line (loss_nonneg fin p)
  next => rw [norm_zero];norm_num

theorem discount_int {U : Set Site} (fin : U.Finite) {s : ℂ} (line : s.re = 1) :
    Integrable (discount U s) (siteLaw critical) := by
  have m : Measurable (discount U s) := by
    apply finite_local_measurable fin
    intro ω ν he
    simp only [discount,loss,core_local he]
  exact Integrable.mono' (integrable_const 1) m.aestronglyMeasurable
    (Eventually.of_forall (discount_le fin line))

theorem signal_int {U : Set Site} (fin : U.Finite) {Z : Config → State} (hl : Local U Z)
    {s : ℂ} (line : s.re = 1) :
    Integrable (fun ω => signal s (Z ω)) (siteLaw critical) := by
  have m : Measurable (fun ω => signal s (Z ω)) := by
    apply finite_local_measurable fin
    intro ω ν he
    rw [hl ω ν he]
  exact Integrable.mono' (integrable_const 1) m.aestronglyMeasurable
    (Eventually.of_forall (fun ω => signal_le line (Z ω)))

theorem Captures.compare {U : Set Site} (fin : U.Finite) (rp : 0 < radius U)
    {Z : Config → State} (hl : Local U Z) {ε δ e : ℝ}
    (cap : Captures U Z ε δ e) (ep : 0 < ε) (small : ε ≤ 1) (dp : 0 ≤ δ)
    {s : ℂ} (line : s.re = 1) :
    ‖actual U s - ∫ ω, signal s (Z ω) ∂siteLaw critical‖ ≤
      2 * radius U ^ (-(1/2:ℝ)) + (‖s‖ * δ + 3*edgeConstant*‖s‖ * ε^(1/3:ℝ)) + 2*e := by
  obtain ⟨E,me,smallE,ok⟩ := cap
  let a := 2 * radius U ^ (-(1/2:ℝ))
  let b := ‖s‖ * δ + 3*edgeConstant*‖s‖ * ε^(1/3:ℝ)
  have ec := edgeConstant_pos
  have na : 0 ≤ a := by unfold a;positivity
  have nb : 0 ≤ b := by unfold b;positivity
  have fi := discount_int fin line
  have gi := signal_int fin hl line
  rw [actual,← integral_sub fi gi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_const (μ := siteLaw critical) (2:ℝ)).indicator me
  have ci := integrable_const (μ := siteLaw critical) (a+b)
  have step : (fun ω => ‖discount U s ω - signal s (Z ω)‖) ≤
      (fun ω => a + b + E.indicator (fun _ => (2:ℝ)) ω) := by
    intro ω
    change ‖discount U s ω - signal s (Z ω)‖ ≤ a + b + E.indicator (fun _ => (2:ℝ)) ω
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      exact (norm_sub_le _ _).trans
        (by linarith only [discount_le fin line ω,signal_le line (Z ω),na,nb])
    · rw [indicator_of_notMem h,add_zero]
      rcases ok ω h with l | t
      · exact (l.bound rp line).trans (le_add_of_nonneg_right nb)
      · exact (t.bound small line).trans (le_add_of_nonneg_left na)
  refine (integral_mono (fi.sub gi).norm (ci.add hi) step).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ci hi,integral_const,probReal_univ,one_smul,integral_indicator me,
    setIntegral_const,smul_eq_mul]
  change a + b + _ ≤ a + b + 2*e
  linarith

end
end KiwiLean.R398.Arm.Transform.Stop
