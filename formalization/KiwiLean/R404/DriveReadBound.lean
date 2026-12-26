import KiwiLean.R404.DriveReadInfluence
import KiwiLean.R404.DriveReadEnergy

/-! A weighted revealment inequality. Optimizing the quadratic
bound controls the sum of squared pivotal probabilities without
requiring an a priori arm exponent. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

open KiwiLean.R404.GPSRoom

namespace Search
variable (h : Search A W) (up : Monotone (fun ω => ω ∈ A))
include h up

theorem weighted (F : Finset Site) (a : Site → ℝ) (t : ℝ) :
    t * (∑ i ∈ F, a i * influence A i) ≤ (∑ i ∈ F, a i ^2 * (crit).real (W i)) + t^2 := by
  let f := tally W F a
  let g := yes A
  have b : Bounded g := bounded_yes h.answer
  have p := h.integrate F a b
  have q := h.square_integrable F a
  have eq : (∑ i ∈ F, a i * influence A i) = 2 * ∫ ω, f ω * g ω ∂crit := by
    unfold f
    rw [h.tally_sum F a b,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      unfold g
      rw [correlation h.answer up,h.answer_projection,mul_left_comm]
  have pay : (∫ ω, (2*t) * (f ω * g ω) ∂crit) ≤ ∫ ω, f ω ^2 + t^2 ∂crit := by
    apply integral_mono (p.const_mul _) (q.add (integrable_const _))
    intro ω
    have low : (g ω)^2 ≤ 1 := by nlinarith [b.small ω,sq_abs (g ω),abs_nonneg (g ω)]
    change (2*t)*(f ω * g ω) ≤ f ω ^2 + t^2
    nlinarith [sq_nonneg (f ω - t*g ω),mul_le_mul_of_nonneg_left low (sq_nonneg t)]
  rw [integral_const_mul,integral_add q (integrable_const _),integral_const,probReal_univ,
    one_smul] at pay
  rw [eq,← h.energy F a]
  exact (show t * (2 * ∫ ω, f ω * g ω ∂crit) =
    2*t * ∫ ω, f ω * g ω ∂crit by ring).le.trans pay

theorem squares (F : Finset Site) {δ : ℝ} (dp : 0 ≤ δ) (low : ∀ i ∈ F, (crit).real (W i) ≤ δ) :
    ∑ i ∈ F, influence A i ^2 ≤ 4*δ := by
  let s := ∑ i ∈ F, influence A i ^2
  have step := h.weighted up F (influence A) (s/2)
  have pay : (∑ i ∈ F, influence A i ^2 * (crit).real (W i)) ≤ s*δ := by
    unfold s
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (low i hi) (sq_nonneg _)
  have eq : (∑ i ∈ F, influence A i * influence A i) = s := by simp only [s,sq]
  rw [eq] at step
  change s ≤ _
  by_contra! no
  nlinarith [mul_pos (show 0 < s by linarith) (sub_pos.mpr no)]

#print axioms weighted
#print axioms squares

end Search

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
