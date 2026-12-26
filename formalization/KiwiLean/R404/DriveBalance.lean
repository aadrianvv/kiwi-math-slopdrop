import KiwiLean.R404.DriveAngularStep

/-! Compare one lattice lag increment with a reference secant.
Away from a fixed corridor the discrepancy can grow only by the
summable step penalty. No multiplicative loss is incurred. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem AngularStep.balance {u K A x t l c z y d ρ : ℝ} (s : AngularStep u K A x t l c)
    (dp : 0 < d) (ds : d ≤ 1/4) (up : 0 < u) (kp : 1 ≤ K) (ap : 0 ≤ A) (ak : A ≤ K)
    (thin : 2*K*u ≤ d/10) (tick : t ≤ 2*u^2) (hi : x ≤ 2*π-d)
    (low : -ρ ≤ y) (matchup : |x - y - z| ≤ ρ) :
    |z + l - angular d y * t| ≤
      max |z| (2*ρ+d+(K+2)*u+π/d*(2*u^2)) + penalty d u A t c := by
  have dl : d ≤ π := by linarith [Real.two_le_pi]
  have jump := abs_le.mp s.jump
  have second : |angular d y * t| ≤ π/d*(2*u^2) := by
    rw [abs_mul,abs_of_nonneg s.elapsed]
    exact mul_le_mul (angular_bound dp dl y) tick s.elapsed (by positivity)
  have sec := abs_le.mp second
  have nonneg := s.penalty_nonneg dp up ap
  have gap := abs_le.mp matchup
  have rp : 0 ≤ ρ := (abs_nonneg _).trans matchup
  have open_left := le_max_left |z| (2*ρ+d+(K+2)*u+π/d*(2*u^2))
  have open_right := le_max_right |z| (2*ρ+d+(K+2)*u+π/d*(2*u^2))
  apply abs_le.mpr
  constructor
  · rcases le_total x y with xy|yx
    · have h := s.lower dp ds up kp ap ak thin hi xy
      linarith only [h,open_left,neg_le_abs z]
    linarith only [open_right,nonneg,jump.1,sec.2,gap.2,yx,rp,dp]
  rcases le_total x d with xd|dx
  · linarith only [open_right,nonneg,jump.2,sec.1,gap.1,xd,low]
  rcases le_total x y with xy|yx
  · linarith only [open_right,nonneg,jump.2,sec.1,gap.1,xy,rp,dp]
  have h := s.upper dp dl thin dx hi yx
  linarith only [h,open_left,le_abs_self z]

#print axioms AngularStep.balance

end
end KiwiLean.R404.Triangular.Drive
