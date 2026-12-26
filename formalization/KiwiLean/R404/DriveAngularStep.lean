import KiwiLean.R404.DriveCot

/-! One-step order estimates for the angular equation.
Only the innermost layer, where the left inequality replaces the
Taylor estimate, needs an additional occupation charge. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

structure AngularStep (u K A x t l c : ℝ) : Prop where
  elapsed : 0 ≤ t
  jump : |l| ≤ (K+2)*u
  shift : 2*K*u ≤ x → |l - cot (x/2)*t| * distEnd x ^ 2 ≤ A*u*t
  left : x ≤ 2*K*u → 0 ≤ l ∧ t ≤ c
  charge : 0 ≤ c

def penalty (d u A t c : ℝ) := A*u*t/(d/10)^2 + (π/d)*c

namespace AngularStep
variable {d u K A x t l c : ℝ} (s : AngularStep u K A x t l c)
include s

theorem penalty_nonneg (dp : 0 < d) (up : 0 < u) (ap : 0 ≤ A) :
    0 ≤ penalty d u A t c := by
  have ep := s.elapsed
  have cp := s.charge
  unfold penalty
  positivity

theorem interior (dp : 0 < d) (thin : 2*K*u ≤ d/10)
    (lo : d/10 ≤ x) (hi : x ≤ 2*π-d) :
    |l - cot (x/2)*t| ≤ penalty d u A t c := by
  have h : d/10 ≤ distEnd x := le_min lo (by linarith)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) s.charge)
  apply (le_div_iff₀ (by positivity : 0 < (d/10)^2)).mpr
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2)
    (abs_nonneg _)).trans (s.shift (thin.trans lo))

theorem upper (dp : 0 < d) (ds : d ≤ π) (thin : 2*K*u ≤ d/10)
    (lo : d ≤ x) (hi : x ≤ 2*π-d) {y : ℝ} (yx : y ≤ x) :
    l ≤ angular d y * t + penalty d u A t c := by
  have h : confine d y ≤ x := max_le ((min_le_left _ _).trans yx) lo
  have mono : cot (x/2) ≤ angular d y := cot_decreasing
    (inner_band dp (confine_bounds ds y)) (inner_band dp ⟨lo,hi⟩) h
  have e := (abs_le.mp (s.interior dp thin (by linarith) hi)).2
  linarith only [e,mul_le_mul_of_nonneg_right mono s.elapsed]

theorem inner (up : 0 < u) (kp : 1 ≤ K) (ak : A ≤ K) (far : 2*K*u ≤ x)
    (low : x ≤ 1/4) : t ≤ 2*(l*x) := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) far
  have sh := s.shift far
  rw [distEnd,min_eq_left (show x ≤ 2*π-x by linarith [Real.two_le_pi])] at sh
  have left := mul_le_mul_of_nonneg_right (neg_le_abs (l-cot (x/2)*t)) (sq_nonneg x)
  have rate := mul_le_mul_of_nonneg_right (cot_mid xp low) (mul_nonneg s.elapsed xp.le)
  have small := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ak up.le) s.elapsed
  apply le_of_mul_le_mul_right _ xp
  linarith only [left,rate,small,sh,mul_le_mul_of_nonneg_right far s.elapsed]

theorem lower (dp : 0 < d) (ds : d ≤ 1/4) (up : 0 < u) (kp : 1 ≤ K)
    (ap : 0 ≤ A) (ak : A ≤ K) (thin : 2*K*u ≤ d/10)
    (hi : x ≤ 2*π-d) {y : ℝ} (xy : x ≤ y) :
    angular d y * t ≤ l + penalty d u A t c := by
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have upper := (le_abs_self _).trans (angular_bound dp dl y)
  have nonneg := s.penalty_nonneg dp up ap
  rcases le_total (d/10) x with lo|lo
  · have h : x ≤ confine d y := le_max_of_le_left (le_min xy hi)
    have mono : angular d y ≤ cot (x/2) := cot_decreasing
      ⟨by linarith,by linarith⟩ (inner_band dp (confine_bounds dl y)) h
    have e := (abs_le.mp (s.interior dp thin lo hi)).1
    linarith only [e,mul_le_mul_of_nonneg_right mono s.elapsed]
  apply (mul_le_mul_of_nonneg_right upper s.elapsed).trans
  rcases le_total x (2*K*u) with near|far
  · obtain ⟨p,q⟩ := s.left near
    have e := s.elapsed
    unfold penalty
    exact le_add_of_nonneg_of_le p (le_add_of_nonneg_of_le (by positivity)
      (mul_le_mul_of_nonneg_left q (by positivity)))
  have e := s.inner up kp ak far (by linarith)
  have xp : 0 < x := lt_of_lt_of_le (by positivity) far
  have lp : 0 ≤ l := nonneg_of_mul_nonneg_left (by linarith only [e,s.elapsed] : 0 ≤ l*x) xp
  apply le_add_of_le_of_nonneg _ nonneg
  rw [div_mul_eq_mul_div,div_le_iff₀ dp]
  linarith only [e,mul_nonneg lp dp.le,mul_le_mul_of_nonneg_right lo lp,
    mul_le_mul_of_nonneg_right Real.pi_le_four s.elapsed]

end AngularStep
#print axioms AngularStep.lower

end
end KiwiLean.R404.Triangular.Drive
