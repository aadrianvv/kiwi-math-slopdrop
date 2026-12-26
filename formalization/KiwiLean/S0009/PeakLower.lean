import KiwiLean.S0009.Candidates

/-! Matching lower bounds. A crossing of scaled length x has
order x² exp(-x) chance to generate a peak of height x. A fixed
spatial band after killing gives order x exp(-x). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt

def driftConstant := exp (-2)^2/(516*2048)
def localConstant (c : ℝ) := c^2/(516*32)

lemma driftConstant_pos : 0 < driftConstant := by unfold driftConstant;positivity
lemma localConstant_pos {c : ℝ} (p : 0 < c) : 0 < localConstant c := by
  unfold localConstant
  positivity

variable (V : Tilt) {x : ℝ} (p : 128 ≤ x) (q : V.speed*x ≤ 1/8)
include p q

theorem drift_lower {h : ℕ} (b : x ≤ h*V.speed) :
    driftConstant*x^2*exp (-x) ≤ (V.through h).real (V.Peak x) := by
  obtain ⟨N,g,l,S,u⟩ := V.drift_candidates p q b
  apply le_trans _ (S.drifted h u)
  unfold driftConstant
  apply le_trans (b := exp (-2)^2/516*(N*exp (-x)))
  · linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ exp (-2)^2*exp (-x) by positivity)]
  gcongr;linarith

theorem band_lower {U : Set Word} {c : ℝ} (cp : 0 < c)
    (low : ∀ a : ℤ, 3 ≤ a*V.speed → a*V.speed ≤ 4 →
      c*exp (1-x) ≤ V.experiment.real (U ∩ {w | x ≤ V.height w a})) :
    localConstant c*x*exp (-x) ≤ V.experiment.real U := by
  obtain ⟨N,g,l,S,u⟩ := V.short_candidates p q
  let A (i : ℕ) := U ∩ {w | x ≤ V.height w (g i)}
  apply le_trans _ (S.killed (A := A) (fun _ _ => inter_subset_left) cp
    (fun i hi => low (g i) (u i hi).1 (u i hi).2) (fun _ _ => inter_subset_right))
  unfold localConstant
  apply le_trans (b := c^2/516*(N*exp (-x)))
  · linarith [mul_le_mul_of_nonneg_right l (show 0 ≤ c^2*exp (-x) by positivity)]
  gcongr;linarith

theorem killed_lower :
    localConstant (exp (-10))*x*exp (-x) ≤ V.experiment.real (V.Peak x) := by
  apply V.band_lower p q (exp_pos _)
  intro a l u
  have E := V.speed_pos
  have D : 0 < (a:ℝ) := pos_of_mul_pos_left (by linarith : 0 < (a:ℝ)*V.speed) E.le
  have Ap : 0 < a := by exact_mod_cast D
  have M : V.dist a ≤ 4 := by
    unfold dist
    rw [←Int.cast_natCast,Int.natCast_natAbs,abs_of_pos Ap]
    exact u
  have H := V.corr_large (by nlinarith) a
  have W : {w | x ≤ V.height w a} ⊆ V.Peak x ∩ {w | x ≤ V.height w a} :=
    fun _ hw => ⟨⟨a,hw⟩,hw⟩
  apply le_trans _ ((V.killed_high Ap.ne' (by linarith : 1 ≤ x) q).trans (measureReal_mono W))
  apply le_trans _ (mul_le_mul_of_nonneg_right H (exp_pos _).le)
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith

end Tilt
end KiwiLean.S0009
