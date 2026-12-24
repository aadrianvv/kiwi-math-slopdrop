import KiwiLean.S0005.HeatGrowth
import KiwiLean.S0005.HeatStein

/-! S0005. Growth of the affine Gaussian rays and the first two
directional derivatives along them. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open ProbabilityTheory MeasureTheory Filter Set Complex
set_option autoImplicit false

def ξ (p : Pair) : ℂ := p.1 + (p.2:ℂ)*I
def ray (z : ℂ) (r : ℝ) (p : Pair) : ℂ := z + r * ξ p

theorem growX : Growth (fun _ p => (p.1:ℂ)) := by
  refine ⟨by unfold Function.uncurry; fun_prop,fun _ _ => ⟨1,1,zero_le_one,?_⟩⟩
  intro _ _ p
  simp only [one_mul,pow_one,weight,norm_real,Real.norm_eq_abs]
  linarith [abs_nonneg p.2]

theorem growY : Growth (fun _ p => (p.2:ℂ)) := by
  refine ⟨by unfold Function.uncurry; fun_prop,fun _ _ => ⟨1,1,zero_le_one,?_⟩⟩
  intro _ _ p
  simp only [one_mul,pow_one,weight,norm_real,Real.norm_eq_abs]
  linarith [abs_nonneg p.1]

theorem growTime : Growth (fun r _ => (r:ℂ)) := by
  refine ⟨by unfold Function.uncurry; fun_prop,fun T ht => ⟨T,0,ht,?_⟩⟩
  intro r hr _
  simpa only [pow_zero,mul_one,norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1] using hr.2

theorem growRay (z : ℂ) : Growth (ray z) :=
  (Growth.const z).add (growTime.mul (growX.add (growY.mul (Growth.const I))))

theorem growGrad (z a : ℂ) (m : ℕ) (k : ℤ) :
    Growth (fun r p => grad m k a (ray z r p)) :=
  ((Growth.const _).mul ((growRay z).wave m (k-1))).add
    ((Growth.const _).mul ((growRay z).wave m (k+1)))

theorem growSlope (z a : ℂ) (i : Mode) : Growth (fun r p => slope i a (ray z r p)) :=
  growGrad z a _ _

theorem growSecond (z a : ℂ) (m : ℕ) (k : ℤ) :
    Growth (fun r p => second m k a (ray z r p)) :=
  ((Growth.const _).mul (growGrad z a m (k-1))).add
    ((Growth.const _).mul (growGrad z a m (k+1)))

theorem growH (z : ℂ) (i : Mode) : Growth (fun r p => i.H (ray z r p)) :=
  (growRay z).wave _ _

theorem growVelocity (z : ℂ) (i : Mode) :
    Growth (fun r p => slope i (ξ p) (ray z r p)) := by
  have v : Growth (fun _ p => ξ p) := growX.add (growY.mul (Growth.const I))
  have w : Growth (fun _ p => star (ξ p)) := by
    have e (p : Pair) : star (ξ p) = (p.1:ℂ) + (p.2:ℂ) * (-I) := by simp [ξ]
    simp_rw [e]
    exact growX.add (growY.mul (Growth.const (-I)))
  exact (((Growth.const _).mul v).mul ((growRay z).wave _ _)).add
    (((Growth.const _).mul w).mul ((growRay z).wave _ _))

theorem velocity_split (i : Mode) (z : ℂ) (p : Pair) :
    slope i (ξ p) z = p.1 * slope i 1 z + p.2 * slope i I z := by
  simp [slope,grad,ξ]
  ring

#print axioms growVelocity
end KiwiLean.S0005.Heat
