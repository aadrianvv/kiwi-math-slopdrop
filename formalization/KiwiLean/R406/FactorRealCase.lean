import KiwiLean.R406.FactorTwoRays
import KiwiLean.R406.FactorSectors
import KiwiLean.R406.Radial
import KiwiLean.R406.SectorEquation
import KiwiLean.R406.ExteriorBarrier

/-! A common interface for the real and nonreal alternatives in the angular classification. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate
open Real Scaling

structure RayData (a : ℝ) (g : ℂ → ℂ) extends Radial g where
  growth : OrderAtMost g (sectorOrder a)
  ones : Set.Infinite {z | g z = 1}
  pair : ∀ z, g z = 1 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)

def Indicators (a d : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ {g C : ℂ → ℂ}, Radial g → Radial C →
    (∀ z, C (rot a*z) * C (rot (-a)*z) = F (g z)^2) →
    ∃ L, Tendsto L atTop atTop ∧ ScaledIndicator L a 1 g ∧
      ScaledIndicator L a (2*d/weight a) C

namespace RayData
variable {a : ℝ} {g : ℂ → ℂ} (p : OpenGap a) (R : RayData a g)
include p

theorem folded {f : ℂ → ℂ} (d : Differentiable ℂ f) (o : OrderAtMost f (sectorOrder a))
    (ne : ∃ z, f z ≠ 0) (s : ∀ z, f (conj z) = conj (f z))
    (many : Set.Infinite {z | f z = 0})
    (rays : ∀ z, f z = 0 → ∃ t : ℝ, 0 ≤ t ∧ (z = rot a*t ∨ z = rot (-a)*t)) :
    ∃ C, Radial C ∧ OrderAtMost C (sectorOrder a) ∧
      ∀ z, C (rot a*z) * C (rot (-a)*z) = f z ^ 2 := by
  have hi : 0 < (rot a).im := by
    simpa [rot,Complex.exp_im] using sin_pos_of_pos_of_lt_pi p.pos (by linarith [p.hi,pi_pos])
  have hr : 0 < (rot a).re := by
    simpa [rot,Complex.exp_re] using cos_pos_of_mem_Ioo
      (show a ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [p.pos,pi_pos],p.hi⟩)
  simp only [rot_neg] at rays ⊢
  obtain ⟨C,dC,oC,ax,m,eq⟩ := Fold.two_rays (norm_rot a) hi hr p.order_pos p.order_lt
    d o ne s many rays
  exact ⟨C,⟨dC,ax,m,shifted_product oC p.order_pos p.order_lt dC ax m⟩,oC,eq⟩

include R

theorem real_case (scale : Indicators a 1 (fun z => 1-z))
    (s : ∀ z, g (conj z) = conj (g z)) : a = α ∧ Pentagon g := by
  obtain ⟨w,hw⟩ := R.many.nonempty
  change g w = 0 at hw
  obtain ⟨C,S,oC,eq⟩ := folded p (f := fun z => 1-g z)
    (differentiable_const _ |>.sub R.entire) (OrderAtMost.one.sub R.growth)
    ⟨w,by simp [hw]⟩ (fun z => by simp [s]) (R.ones.mono (fun _ hz => sub_eq_zero.mpr (Eq.symm hz)))
    (fun z h => R.pair z (sub_eq_zero.mp h).symm)
  obtain ⟨L,big,main,factor⟩ := scale R.toRadial S eq
  have B := translated_barrier p big main R.growth R.entire R.axis R.many
  obtain ⟨J,A,T⟩ := Continuant.second_sector p big main factor ⟨w,hw⟩ R.entire R.growth
    S.entire oC eq B
  exact ⟨T.exceptional,T.equation R.entire⟩

end RayData
end KiwiLean.R406
