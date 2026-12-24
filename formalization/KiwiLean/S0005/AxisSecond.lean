import KiwiLean.S0005.AxisPolar

/-! # The second directional derivative of a lifted scalar mode -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open scoped RealInnerProductSpace
set_option autoImplicit false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def variation (e : E) (i : Mode) (v z : E) : ℂ :=
  (order i:ℂ) * tangent v v z -
    (i.k:ℂ)*Complex.I*(tangent e v z * proj v z + proj e z * tangent v v z : ℝ)

def quadratic (e : E) (i : Mode) (v z : E) : ℂ :=
  (linear e i v z - proj v z) * linear e i v z + variation e i v z

def second (e : E) (i : Mode) (v z : E) : ℂ :=
  val e i z * quadratic e i v z

variable {f : ℝ → E} {v : E} {t : ℝ}

theorem tangent_deriv (e : E) {s : ℝ} (h : HasDerivAt f (s • v) t) (nz : f t ≠ 0) :
    HasDerivAt (fun u => tangent e v (f u))
      (-(s * (tangent e v (f t) * proj v (f t) + proj e (f t) * tangent v v (f t))) /
        ‖f t‖) t := by
  have a := ((proj_deriv e h nz).mul (proj_deriv v h nz)).const_sub ⟪v,e⟫
  convert a using 1 <;> try rfl
  simp only [tangent,proj,real_inner_smul_right,real_inner_smul_left]
  ring

theorem linear_deriv (e : E) (i : Mode) {s : ℝ} (h : HasDerivAt f (s • v) t) (nz : f t ≠ 0) :
    HasDerivAt (fun u => linear e i v (f u))
      ((s:ℂ) * variation e i v (f t) / ‖f t‖) t := by
  have a := ((proj_deriv v h nz).ofReal_comp.const_mul (order i:ℂ)).add
    ((tangent_deriv e h nz).ofReal_comp.const_mul ((i.k:ℂ)*Complex.I))
  convert a using 1 <;> try rfl
  simp only [variation,tangent,proj,real_inner_smul_right,real_inner_smul_left]
  push_cast
  ring

theorem second_deriv (e : E) (i : Mode) {s : ℝ} (h : HasDerivAt f (s • v) t) (nz : f t ≠ 0) :
    HasDerivAt (fun u => first e i v (f u)) ((s:ℂ) * second e i v (f t)) t := by
  have a := (((radius_deriv h nz).ofReal_comp.pow (2*i.p+1)).mul (wave_deriv e i.k h nz)).mul
    (linear_deriv e i h nz)
  convert a using 1 <;> try rfl
  have nr : (‖f t‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have hp : proj (s • v) (f t) = s * proj v (f t) := by
    rw [proj,real_inner_smul_right,proj,mul_div_assoc]
  have ht : tangent e (s • v) (f t) = s * tangent e v (f t) := by
    rw [tangent,real_inner_smul_left,hp,tangent]
    ring
  simp only [second,val,quadratic,Pi.mul_apply,Pi.pow_apply,Nat.add_sub_cancel,hp,ht]
  unfold linear order
  push_cast
  field_simp
  ring

#print axioms second_deriv
end KiwiLean.S0005.Axis.Polar
