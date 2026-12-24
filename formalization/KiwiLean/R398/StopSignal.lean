import KiwiLean.R398.RadialBounds
import KiwiLean.R398.TransformError

/-!
# Comparing a stopped radial state to the actual wired terminal loss

A clock stop is harmless by discounting. At an angular stop we need
only that a nonempty core survives and that its additional log loss
is small. No transform-valued terminal estimate is assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop

open KiwiLean.R404.Triangular Complex Set Filter MeasureTheory Radial
open scoped Real Topology
noncomputable section

structure State where
  angle : ℝ
  clock : ℝ
  range : angle ∈ Icc (0:ℝ) (2*π)
  elapsed : 0 ≤ clock

def initial : State := ⟨0,0,⟨le_rfl,by positivity⟩,le_rfl⟩

def decay (s : ℂ) (t : ℝ) : ℂ := exp (-s * t)

def signal (s : ℂ) (z : State) : ℂ := decay s z.clock * value s z.angle

theorem signal_initial (s : ℂ) : signal s initial = transform s := by
  simp [signal,initial,decay,value_zero]

theorem decay_norm {s : ℂ} (line : s.re = 1) (t : ℝ) :
    ‖decay s t‖ = Real.exp (-t) := by simp [decay,norm_exp,line]

theorem decay_le {s : ℂ} (line : s.re = 1) {t : ℝ} (p : 0 ≤ t) :
    ‖decay s t‖ ≤ 1 := by rw [decay_norm line,Real.exp_le_one_iff];linarith

theorem signal_norm {s : ℂ} (line : s.re = 1) (z : State) :
    ‖signal s z‖ ≤ Real.exp (-z.clock) := by
  rw [signal,norm_mul,decay_norm line]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (value_norm (by linarith) z.range)

theorem signal_le {s : ℂ} (line : s.re = 1) (z : State) : ‖signal s z‖ ≤ 1 :=
  (signal_norm line z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr z.elapsed))

theorem decay_deriv (s : ℂ) (t : ℝ) : HasDerivAt (decay s) (decay s t * -s) t := by
  have h := ((hasDerivAt_id' (t:ℂ)).const_mul (-s)).cexp
  rw [mul_one] at h
  exact h.comp_ofReal

theorem decay_lipschitz {s : ℂ} (line : s.re = 1) {t u : ℝ} (p : 0 ≤ t) (le : t ≤ u) :
    ‖decay s u - decay s t‖ ≤ ‖s‖ * (u-t) := by
  have b (x : ℝ) (h : x ∈ Ico t u) : ‖decay s x * -s‖ ≤ ‖s‖ := by
    rw [norm_mul,norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (decay_le line (p.trans h.1))
  exact norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x _ => (decay_deriv s x).hasDerivWithinAt) b u (right_mem_Icc.mpr le)

def LongStop (U : Set Site) (z : State) (ω : Config) : Prop :=
  Real.log (radius U)/2 ≤ z.clock ∧ (0 < radius (core U ω) → z.clock ≤ loss U ω)

def TipStop (U : Set Site) (ε δ : ℝ) (z : State) (ω : Config) : Prop :=
  2*π-z.angle ≤ ε ∧ 0 < radius (core U ω) ∧ z.clock ≤ loss U ω ∧ loss U ω - z.clock ≤ δ

theorem LongStop.bound {U : Set Site} {z : State} {ω : Config} (stop : LongStop U z ω)
    (rp : 0 < radius U) {s : ℂ} (line : s.re = 1) :
    ‖discount U s ω - signal s z‖ ≤ 2 * radius U ^ (-(1/2:ℝ)) := by
  have clock : Real.exp (-z.clock) ≤ radius U ^ (-(1/2:ℝ)) := by
    rw [Real.rpow_def_of_pos rp,Real.exp_le_exp]
    linarith [stop.1]
  have term : ‖discount U s ω‖ ≤ Real.exp (-z.clock) := by
    rw [discount]
    split
    next p =>
      rw [show exp (-s * loss U ω) = decay s (loss U ω) from rfl,decay_norm line,Real.exp_le_exp]
      exact neg_le_neg (stop.2 p)
    next => rw [norm_zero];exact (Real.exp_pos _).le
  exact (norm_sub_le _ _).trans (by linarith only [clock,term,signal_norm line z])

theorem TipStop.bound {U : Set Site} {ε δ : ℝ} {z : State} {ω : Config}
    (stop : TipStop U ε δ z ω) (small : ε ≤ 1) {s : ℂ} (line : s.re = 1) :
    ‖discount U s ω - signal s z‖ ≤
      ‖s‖ * δ + 3 * edgeConstant * ‖s‖ * ε^(1/3:ℝ) := by
  obtain ⟨ang,rp,le,late⟩ := stop
  have left : π ≤ z.angle := by linarith [Real.two_le_pi]
  have edge := near_right (s := s) (by linarith) ⟨left,z.range.2⟩
  have dist : (2*π-z.angle)^(1/3:ℝ) ≤ ε^(1/3:ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr z.range.2) ang (by norm_num)
  rw [discount,ite_eq_left rp,signal]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (decay s z.clock) _).trans
  apply add_le_add
  · exact (decay_lipschitz line z.elapsed le).trans
      (mul_le_mul_of_nonneg_left late (norm_nonneg _))
  · rw [← mul_one (decay s z.clock),mul_assoc,one_mul,← mul_sub,norm_mul]
    have ec := edgeConstant_pos
    exact (mul_le_of_le_one_left (norm_nonneg _) (decay_le line z.elapsed)).trans
      (edge.trans (mul_le_mul_of_nonneg_left dist (by positivity)))

end
end KiwiLean.R398.Arm.Transform.Stop
