import KiwiLean.R404.Dec23CriticalPaperLimits
import KiwiLean.R404.Dec23GPSPhysicalDGLZCost
/-! Genuine ordinary critical inputs for the signed, marked omission argument.
No mixed-field inequality is used here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSLocal
open Set Filter MeasureTheory Real PhysicalArm GPSMarks ArmMenger KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem unmarked_mixed_four_from_critical_papers {D:ℝ→Set Site} (papers:CriticalPaperLimits D):
    ∃N:ℕ,UnmarkedMixedFour D N:=by
  obtain ⟨S,h⟩:=(critical_orders_from_literature papers).fixed_four
  obtain ⟨U,d,dp,H⟩:=(critical_orders_from_literature papers).coarse 4 (Or.inl rfl)
  let N:=max 1 ⌈max S U⌉₊
  have n1:1≤N:=le_max_left _ _
  have nr:(1:ℝ)≤N:=by exact_mod_cast n1
  have NU:max S U≤(N:ℝ):=(Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈max S U⌉₊))
  refine ⟨N,n1,?_,?_⟩
  · intro u nu
    have u1:1≤u:=nr.trans nu
    obtain ⟨C,V⟩:=h u ((le_max_left _ _).trans (NU.trans nu))
    obtain ⟨v0,vh⟩:=eventually_atTop.mp V
    let A:=max 1 (max C ((max 1 v0)^(5/4:ℝ)))
    have a1:1≤A:=le_max_left _ _
    refine ⟨A,zero_le_one.trans a1,?_⟩
    intro v uv
    have vp:0<v:=by linarith only [u1,uv]
    have exp0:(0:ℝ)≤5/4:=by norm_num
    have est:weight D critical 4 u v * v^(5/4:ℝ)≤A:=by
      by_cases good:v0≤v
      · exact (vh v good).trans ((le_max_left _ _).trans (le_max_right _ _))
      · apply (mul_le_of_le_one_left (rpow_nonneg vp.le _) (show weight D critical 4 u v≤1 from measureReal_le_one)).trans
        exact (rpow_le_rpow vp.le ((lt_of_not_ge good).le.trans (le_max_right _ _)) exp0).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    change weight D critical 4 u v≤_
    rw [div_rpow (zero_le_one.trans u1) vp.le,←mul_div_assoc,le_div_iff₀ (rpow_pos_of_pos vp _)]
    exact est.trans (le_mul_of_one_le_right (zero_le_one.trans a1) (Real.one_le_rpow u1 exp0))
  · let A:=max 1 d⁻¹
    have a1:1≤A:=le_max_left _ _
    refine ⟨A,zero_le_one.trans a1,?_⟩
    intro u v nu uv
    have up:0<u:=zero_lt_one.trans_le (nr.trans nu)
    have lt:u<v:=by linarith only [up,uv]
    have pos:=div_pos up (up.trans lt)
    change weight D critical 4 u v≤_
    by_cases small:u/v≤d
    · have hsmall:=H u v ((le_max_right _ _).trans (NU.trans nu)) lt small
      norm_num at hsmall
      exact hsmall.trans (le_mul_of_one_le_left pos.le a1)
    · apply (show weight D critical 4 u v≤1 from measureReal_le_one).trans
      calc (1:ℝ)=d⁻¹*d:=(inv_mul_cancel₀ dp.ne').symm
           _≤A*(u/v):=mul_le_mul (le_max_right _ _) (lt_of_not_ge small).le dp.le (zero_le_one.trans a1)
#print axioms unmarked_mixed_four_from_critical_papers
end KiwiLean.R404.Triangular.GPSLocal