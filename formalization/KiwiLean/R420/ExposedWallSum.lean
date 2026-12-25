module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! # Localization by a section on an exposed wall

This signed sum argument uses strict positivity only on indices outside
the wall, with no positivity assumption on indices lying on the wall.
The wall section is the nonnegative combination of vertex classes
obtained after subtracting its supporting linear piece. -/
public section
noncomputable section
namespace KiwiLean.R420.ExposedSum
set_option autoImplicit false

theorem kernel_annihilated_outside {V A : Type*} [Fintype V] [CommRing A] [Algebra ℝ A]
    {C : Finset V} {w : V → ℝ} {x : V → A} {l a : A} {r : ℕ} (sign : ℝ)
    (tr : A →ₗ[ℝ] ℝ) (on : ∀ v ∈ C, w v=0) (offC : ∀ v ∉ C, 0<w v)
    (weight : ∑ v, w v • x v=l) (hz : l^(r+1)*a=0)
    (localPos : ∀ v ∉ C, x v*a ≠ 0 → 0 < sign*tr (x v*(l^r*a*a))) :
    ∀ v ∉ C, x v*a=0 := by
  classical
  let b := l^r*a*a
  let term (j : V) := sign * tr ((w j • x j)*b)
  have factor (j : V) : term j = w j * (sign * tr (x j*b)) := by
    simp only [term,smul_mul_assoc,map_smul,smul_eq_mul]
    ring
  have pos (v : V) (out : v ∉ C) (nz : x v*a ≠ 0) : 0 < term v := by
    rw [factor]
    exact mul_pos (offC _ out) (localPos v out nz)
  have ge (v : V) : 0 ≤ term v := by
    by_cases inside : v ∈ C
    · rw [factor,on _ inside,zero_mul]
    by_cases nz : x v*a ≠ 0
    · exact (pos v inside nz).le
    rw [factor,show x v*b = l^r*(x v*a)*a by dsimp [b]; ring,
      not_ne_iff.mp nz,mul_zero,zero_mul,map_zero,mul_zero,mul_zero]
  have total : ∑ v, term v = 0 := by
    unfold term
    rw [← Finset.mul_sum,← map_sum,← Finset.sum_mul,weight]
    rw [show l*b = (l^(r+1)*a)*a by dsimp [b]; rw [pow_succ]; ring,
      hz,zero_mul,map_zero,mul_zero]
  intro v out
  by_contra nz
  exact (Finset.sum_pos' (fun u _ => ge u)
    ⟨v,Finset.mem_univ _,pos v out nz⟩).ne' total

#print axioms kernel_annihilated_outside
end KiwiLean.R420.ExposedSum
