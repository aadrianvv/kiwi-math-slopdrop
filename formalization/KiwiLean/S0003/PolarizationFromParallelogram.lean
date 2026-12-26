import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace KiwiLean.S0003
open Set Metric
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def energyPolar (E : F → ℝ) (x y : F) : ℝ := (E (x+y)-E (x-y))/4

section Quad
variable (E : F → ℝ) (hh : ∀ (c:ℝ) (x:F),E (c • x)=c^2*E x)
    (hp : ∀ x y,E (x+y)+E (x-y)=2*E x+2*E y)

include hh in
theorem energy_neg (x : F) : E (-x)=E x := by
  simpa using hh (-1) x

include hh in
theorem polar_symm (x y : F) : energyPolar E x y=energyPolar E y x := by
  unfold energyPolar
  rw [add_comm x y,show y-x= -(x-y) by abel,energy_neg E hh]

include hh in
theorem polar_zero_left (y : F) : energyPolar E 0 y=0 := by
  unfold energyPolar
  rw [zero_add,zero_sub,energy_neg E hh]
  ring

omit [NormedSpace ℝ F] in
include hp in
theorem polar_midpoint (x y z : F) :
    energyPolar E (x+y) z + energyPolar E (x-y) z=2*energyPolar E x z := by
  have P := hp (x+z) y
  have M := hp (x-z) y
  rw [show (x+z)+y=(x+y)+z by abel,show (x+z)-y=(x-y)+z by abel] at P
  rw [show (x-z)+y=(x+y)-z by abel,show (x-z)-y=(x-y)-z by abel] at M
  unfold energyPolar
  linarith

include hh hp in
theorem polar_double (x z : F) : energyPolar E (x+x) z=2*energyPolar E x z := by
  have H := polar_midpoint E hp x x z
  rw [sub_self,polar_zero_left E hh,add_zero] at H
  exact H

include hh hp in
theorem polar_add_left (x y z : F) :
    energyPolar E (x+y) z=energyPolar E x z+energyPolar E y z := by
  have H := polar_midpoint E hp (x+y) (x-y) z
  rw [show (x+y)+(x-y)=x+x by abel,show (x+y)-(x-y)=y+y by abel,
      polar_double E hh hp,polar_double E hh hp] at H
  linarith

include hh hp in
theorem polar_add_right (x y z : F) :
    energyPolar E x (y+z)=energyPolar E x y+energyPolar E x z := by
  rw [polar_symm E hh x (y+z),polar_add_left E hh hp,
    polar_symm E hh y x,polar_symm E hh z x]

include hh hp in
/-- Positivity and the parallelogram identity bound scalar polarization on
the actual real unit interval, without continuity of the energy on L². -/
theorem polar_bounded (hn : ∀ x,0≤E x) (x y : F) (t : ℝ) (ht : |t|≤1) :
    |energyPolar E (t • x) y|≤(E x+E y)/2 := by
  have T : t^2≤1 := by
    have H := pow_le_pow_left₀ (abs_nonneg t) ht 2
    simpa [sq_abs] using H
  have hE : E (t • x) ≤ E x := by
    rw [hh]
    simpa using mul_le_mul_of_nonneg_right T (hn x)
  have H := hp (t • x) y
  unfold energyPolar
  apply abs_le.mpr
  constructor <;> linarith [hn (t • x+y),hn (t • x-y)]

include hh hp in
/-- Scalar linearity on each affine line is a consequence of positivity,
additivity, and a bounded real neighbourhood, rather than global L²
continuity of the possibly unbounded energy. -/
theorem polar_real_smul_left (hn : ∀ x,0≤E x) (x y : F) (t : ℝ) :
    energyPolar E (t • x) y=t*energyPolar E x y := by
  let f : ℝ →+ ℝ := {
    toFun := fun s => energyPolar E (s • x) y
    map_zero' := by rw [zero_smul,polar_zero_left E hh]
    map_add' := fun a b => by rw [add_smul,polar_add_left E hh hp] }
  have hb : Bornology.IsBounded (f '' ball (0:ℝ) 1) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨(E x+E y)/2,?_⟩
    rintro z ⟨s,hs,rfl⟩
    have hS : |s|≤1 := by
      have Hs : |s|<1 := by simpa [mem_ball,Real.dist_eq] using hs
      exact Hs.le
    simpa [f,Real.norm_eq_abs] using polar_bounded E hh hp hn x y s hS
  have hc : Continuous f := f.continuous_of_isBounded_nhds_zero (ball_mem_nhds _ zero_lt_one) hb
  have HE := map_real_smul f hc t (1:ℝ)
  simpa [f,smul_eq_mul] using HE

include hh hp in
/-- Exact polarization on any real normed form domain, also without a
topology in which the full energy is continuous. -/
theorem energy_quadratic_expansion (hn : ∀ x,0≤E x) (x y : F) (t : ℝ) :
    E (x+t • y)=E x+t*(E (x+y)-E x-E y)+t^2*E y := by
  have H (a b : F) : E (a+b)=E a+E b+2*energyPolar E a b := by
    unfold energyPolar
    linarith [hp a b]
  rw [H x (t • y),hh,polar_symm E hh x (t • y),
    polar_real_smul_left E hh hp hn y x t,polar_symm E hh y x]
  have HC : E (x+y)-E x-E y=2*energyPolar E x y := by linarith [H x y]
  rw [HC]
  ring

end Quad
#print axioms energy_quadratic_expansion
end
end KiwiLean.S0003
