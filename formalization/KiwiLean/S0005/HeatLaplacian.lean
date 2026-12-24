import KiwiLean.S0005.HeatGradient

/-! S0005. The second directional derivatives have angular shifts
of two, which cancel in the trace. -/
noncomputable section
namespace KiwiLean.S0005.Heat
open Complex
set_option autoImplicit false

def slope (i : Mode) (a z : ℂ) : ℂ := grad (2*i.p+1) i.k a z
def second (p : ℕ) (k : ℤ) (a z : ℂ) : ℂ :=
  ((p+2:ℂ)+k)/2 * a * grad p (k-1) a z +
  ((p+2:ℂ)-k)/2 * star a * grad p (k+1) a z

variable {f : ℝ → ℂ} {a : ℂ} {x : ℝ}
theorem slope_deriv (i : Mode) (h : HasDerivAt f a x) (nz : f x ≠ 0) :
    HasDerivAt (fun t => i.up.H (f t)) (slope i a (f x)) x := by
  simpa only [slope,Mode.H,Mode.up,Nat.mul_add,Nat.mul_one] using
    harmonic_deriv (2*i.p+1) i.k h nz

theorem second_deriv (i : Mode) (u : ℝ) (h : HasDerivAt f ((u:ℂ)*a) x) (nz : f x ≠ 0) :
    HasDerivAt (fun t => slope i a (f t))
      ((u:ℂ) * second (2*i.p) i.k a (f x)) x := by
  let p := 2*i.p
  let k := i.k
  change HasDerivAt (fun t => grad (p+1) k a (f t)) ((u:ℂ) * second p k a (f x)) x
  have g := ((harmonic_deriv p (k-1) h nz).const_mul ((((p+1:ℕ):ℂ)+1+k)/2*a)).add
    ((harmonic_deriv p (k+1) h nz).const_mul ((((p+1:ℕ):ℂ)+1-k)/2*star a))
  convert g using 1
  · rfl
  unfold second grad
  simp only [Complex.star_def,Complex.conj_ofReal, map_mul]
  push_cast
  ring

theorem laplace (i : Mode) (z : ℂ) :
    second (2*i.p) i.k 1 z + second (2*i.p) i.k I z = 2 * (i.lap:ℂ) * i.H z := by
  simp only [second,grad,Mode.lap,Mode.H,star_one,Complex.star_def,Complex.conj_I,
    sub_add_cancel,add_sub_cancel_right]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

#print axioms laplace
end KiwiLean.S0005.Heat
