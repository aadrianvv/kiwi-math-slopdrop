import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-! Explicit physical collar and visibility radii, valid for arbitrary
cofinal REAL mesh rates. There is no small-mesh or rounded-length
positivity assumption and no freedom to choose incompatible radii. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace KiwiLean.R404.GPSOwner

def inner (b R:ℝ):ℕ:=⌊b^3*R⌋₊+3
def outer (b R:ℝ):ℕ:=⌊b*R/8⌋₊

theorem concrete_radii {R b ρ:ℝ} (pos:0<R) (bp:0<b) (b8:b≤1/8) (br:b≤8*ρ)
    (room:3≤b^3*R) (room':16≤b*R):
    2≤ inner b R ∧ inner b R≤outer b R ∧ b^3≤((inner b R-1:ℕ):ℝ)/R ∧
    (outer b R:ℝ)/R≤ρ ∧ (outer b R:ℝ)≤2*(b*R) ∧ (inner b R:ℝ)≤2*b^3*R ∧ b*R≤16*(outer b R:ℝ):=by
  let s:=inner b R;let t:=outer b R
  have n:(inner b R:ℝ)=(⌊b^3*R⌋₊:ℝ)+3:=by simp [inner]
  have sub:((inner b R-1:ℕ):ℝ)=(⌊b^3*R⌋₊:ℝ)+2:=by simp [inner]
  have sl:(⌊b^3*R⌋₊:ℝ)≤b^3*R:=Nat.floor_le (by positivity)
  have su:b^3*R<(⌊b^3*R⌋₊:ℝ)+1:=Nat.lt_floor_add_one _
  have tl:(outer b R:ℝ)≤b*R/8:=Nat.floor_le (by positivity)
  have tu:b*R/8<(outer b R:ℝ)+1:=Nat.lt_floor_add_one _
  have ib:(inner b R:ℝ)≤2*b^3*R:=by linarith only [n,room,sl]
  have ot:b*R≤16*(outer b R:ℝ):=by linarith only [room',tu]
  have tiny:b^2≤(1/8:ℝ)^2:=pow_le_pow_left₀ bp.le b8 2
  have se:2*b^3*R≤b*R/16:=by nlinarith only [mul_le_mul_of_nonneg_right tiny (mul_nonneg bp.le pos.le),mul_nonneg bp.le pos.le]
  refine ⟨by unfold inner;omega,?_,?_,?_,by linarith only [tl,room'],ib,ot⟩
  · exact_mod_cast (ib.trans (se.trans (by linarith only [ot] : b*R/16≤(outer b R:ℝ))))
  · rw [le_div_iff₀ pos,sub];linarith only [su]
  · rw [div_le_iff₀ pos];linarith only [tl,mul_le_mul_of_nonneg_right br pos.le]

theorem eventual_radii {K:Type*} {l:Filter K} {R:K→ℝ} (mesh:Tendsto R l atTop)
    {b ρ:ℝ} (bp:0<b) (b8:b≤1/8) (br:b≤8*ρ):
    ∃e>0,∀ᶠ n in l,2≤ inner b (R n) ∧ inner b (R n)≤outer b (R n) ∧
         e≤((inner b (R n)-1:ℕ):ℝ)/R n ∧ (outer b (R n):ℝ)/R n≤ρ ∧
         (outer b (R n):ℝ)≤2*(b*R n) ∧ (inner b (R n):ℝ)≤2*b^3*R n ∧ b*R n≤16*(outer b (R n):ℝ):=by
  refine ⟨b^3,pow_pos bp _,?_⟩
  filter_upwards [mesh.eventually_gt_atTop 0,mesh.eventually_ge_atTop (3/b^3),mesh.eventually_ge_atTop (16/b)] with n rp lo hi
  exact concrete_radii rp bp b8 br (by simpa only [mul_comm] using (div_le_iff₀ (pow_pos bp 3)).mp lo)
    (by simpa only [mul_comm] using (div_le_iff₀ bp).mp hi)

#print axioms concrete_radii
#print axioms eventual_radii
end KiwiLean.R404.GPSOwner
