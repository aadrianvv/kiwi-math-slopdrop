import KiwiLean.R406.JoinEdge

/-! Gluing two holomorphic charts along the two sides of the logarithm
cut. A bounded chart on the slit plane gives a constant function. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling

structure Gluing (a : ℝ) (A B : ℂ → ℂ) : Prop where
  angle : OpenGap a
  first : DifferentiableOn ℂ A (strip π)
  second : DifferentiableOn ℂ B (strip a)
  upper : ∀ z ∈ lower a, A (slide π z) = B z
  down : ∀ z ∈ strip a, 0 < z.im → A (slide (-π) z) = B z
  bound : ∀ z ∈ strip π, ‖A z‖ ≤ 1

def pasted (A B : ℂ → ℂ) (z : ℂ) :=
  if |z.im| < π then A z else if 0 ≤ z.im then B (slide (-π) z) else B (slide π z)

namespace Gluing
variable {a : ℝ} {A B : ℂ → ℂ} (G : Gluing a A B)
include G

lemma plus {z : ℂ} (hz : z ∈ strip a) : pasted A B (slide π z) = B z := by
  have H := abs_lt.mp (show |z.im| < a from hz)
  have E : 0 ≤ (slide π z).im := by rw [slide_im];linarith [G.angle.hi,pi_pos]
  unfold pasted
  rw [ite_eq_left E]
  split_ifs with h
  · exact G.upper _ ⟨hz,by
      change z.im < 0
      rw [slide_im,abs_lt] at h
      linarith⟩
  simp [slide]

lemma minus {z : ℂ} (hz : z ∈ strip a) : pasted A B (slide (-π) z) = B z := by
  have H := abs_lt.mp (show |z.im| < a from hz)
  have E : (slide (-π) z).im < 0 := by rw [slide_im];linarith [G.angle.hi,pi_pos]
  unfold pasted
  rw [ite_eq_right (not_le.mpr E)]
  split_ifs with h
  · rw [slide_im,abs_lt] at h
    exact G.down _ hz (by linarith)
  rw [slide_back]

lemma high {z : ℂ} (hz : slide (-π) z ∈ strip a) : pasted A B z = B (slide (-π) z) := by
  simpa only [slide_back] using G.plus hz

lemma low {z : ℂ} (hz : slide π z ∈ strip a) : pasted A B z = B (slide π z) := by
  simpa [slide] using G.minus hz

lemma diff : DifferentiableOn ℂ (pasted A B) (strip (π+a)) := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  have H := abs_lt.mp (show |z.im| < π+a from hz)
  have p := G.angle.pos
  by_cases L : z ∈ strip π
  · apply (G.first.differentiableAt ((strip_open π).mem_nhds L)).congr_of_eventuallyEq
    exact ((strip_open π).eventually_mem L).mono (fun w hw => ite_eq_left hw)
  have N : ¬ |z.im| < π := L
  rw [abs_lt,not_and_or,not_lt,not_lt] at N
  rcases N with N | N
  · have K : slide π z ∈ strip a := by
      change |(slide π z).im| < a
      rw [slide_im,abs_lt];constructor <;> linarith
    apply ((G.second.differentiableAt ((strip_open a).mem_nhds K)).comp z
      (slide_diff _ _)).congr_of_eventuallyEq
    exact ((slide_cont π).continuousAt.eventually ((strip_open a).eventually_mem K)).mono
      (fun _ hw => G.low hw)
  · have K : slide (-π) z ∈ strip a := by
      change |(slide (-π) z).im| < a
      rw [slide_im,abs_lt];constructor <;> linarith
    apply ((G.second.differentiableAt ((strip_open a).mem_nhds K)).comp z
      (slide_diff _ _)).congr_of_eventuallyEq
    exact ((slide_cont (-π)).continuousAt.eventually ((strip_open a).eventually_mem K)).mono
      (fun _ hw => G.high hw)

lemma period {z : ℂ} (h : z ∈ strip (π+a)) (k : z+turn ∈ strip (π+a)) :
    pasted A B (z+turn) = pasted A B z := by
  have H := abs_lt.mp (show |z.im| < π+a from h)
  have K := abs_lt.mp (show |(z+turn).im| < π+a from k)
  rw [Complex.add_im,turn_im] at K
  have L : slide π z ∈ strip a := by
    change |(slide π z).im| < a
    rw [slide_im,abs_lt];constructor <;> linarith
  rw [show z+turn = slide π (slide π z) by unfold slide turn; ring,G.plus L,G.low L]

lemma bounded (z : ℂ) (hz : |z.im| ≤ π) : ‖pasted A B z‖ ≤ 1 := by
  have K : z ∈ strip (π+a) := hz.trans_lt (lt_add_of_pos_right _ G.angle.pos)
  have D := G.diff.continuousOn.continuousAt ((strip_open _).mem_nhds K)
  have L : Tendsto (fun r : ℝ => (r:ℂ)*z) (𝓝[<] 1) (𝓝 z) := by
    simpa [Pi.mul_def] using ((Complex.continuous_ofReal.mul (continuous_const (y := z))).continuousWithinAt
      (x := 1) (s := Iio 1)).tendsto
  apply le_of_tendsto ((D.tendsto.comp L).norm)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r h hp
  have T : |((r:ℂ)*z).im| < π := by
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hz hp.le).trans_lt
      (mul_lt_of_lt_one_left pi_pos h)
  change ‖pasted A B (r*z)‖ ≤ 1
  rw [pasted,ite_eq_left T]
  exact G.bound _ T

theorem rigid (z : ℂ) (hz : z ∈ strip π) : A z = A 0 := by
  have H := periodic_rigid (lt_add_of_pos_right π G.angle.pos)
    (show π+a ≤ 2*π by linarith [G.angle.hi,pi_pos]) G.diff (fun _ => G.period)
    (show (0:ℝ) < 1 by norm_num) (M := 1)
    (fun z hz => by simpa using G.bounded z hz) _ (strip_mono
      (le_add_of_nonneg_right G.angle.pos.le) hz)
  change |z.im| < π at hz
  simpa [pasted,hz,pi_pos] using H

end Gluing
end Scaling
end KiwiLean.R406
