import KiwiLean.R412.ShapeGrid

/-!
# R412: the exact terminal prolongation

Set each nominal terminal edge to the common length 100b(1+M),
where M bounds every unprolonged score including noise. At a bare
single edge the two endpoint prolongations are independent.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Scheme.Trial
open Adaptive Bump Perturbation

variable {X J I E : Type*} {B L : Type} [Fintype X] [Fintype J] [Fintype I] [Nonempty I]
  [Fintype E] [Fintype L] [DecidableEq L] {R : Scheme X J I B L E}
  [DecidableEq X] (T : R.Trial) (H : R.LocalTests)

def extra (e : E) := T.longer - R.amp*T.length e

include H

omit [DecidableEq X] in
theorem positive_amp : 0 < R.amp := by
  obtain ⟨x⟩ := H.connected.nonempty
  have hc := (H.toChecks.schedule x).count
  have hm : 0 < R.M := Nat.succ_pos _ |>.trans_le hc
  have hb : (0:ℝ) < R.b := by exact_mod_cast (show 0 < R.b by
    have hu := H.allowance
    unfold StarPlan.allowance at hu
    omega)
  unfold amp amplification
  positivity

theorem cap_nn : 0 ≤ T.cap := by
  have hp : 0 ≤ peak univ T.length := by
    unfold peak
    split
    · next hu =>
      obtain ⟨e,he⟩ := hu
      exact (T.score_bounds H e (R.ruler e).right).1.trans (le_sup' T.length he)
    · exact le_rfl
  exact add_nonneg (mul_nonneg (positive_amp H).le hp) (by unfold maxNoise lip; positivity)

theorem term_length {k : ℕ} (hk : (k:ℝ) ≤ R.b) :
    4*((k:ℝ)*T.cap) < T.longer := by
  have hp := T.cap_nn H
  have hb : (0:ℝ) < R.b := T.O.pos
  unfold longer
  linarith [mul_le_mul_of_nonneg_right hk hp,mul_nonneg hb.le hp]

theorem extra_large (e : E) : R.maxNoise < T.extra e := by
  have hh : T.cap < T.longer := by
    have hu := T.term_length H (k := 1) (by simpa using T.O.one)
    push_cast at hu
    linarith [T.cap_nn H]
  have hp := mul_le_mul_of_nonneg_left (le_peak T.length (mem_univ e)) (positive_amp H).le
  unfold cap at hh
  unfold extra
  linarith

theorem extra_nn (e : E) : 0 ≤ T.extra e :=
  (show 0 ≤ R.maxNoise by unfold maxNoise lip; positivity).trans (T.extra_large H e).le

end KiwiLean.R412.Routing.Scheme.Trial
