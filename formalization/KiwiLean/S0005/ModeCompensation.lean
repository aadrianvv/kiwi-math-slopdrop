import KiwiLean.S0005.ModeJet

/-! S0005. Compensation cancels the drift. Subtracting the
occupation of a joined mode also cancels the drift of a product,
leaving four terms in the cross term between two such residuals. -/
noncomputable section
namespace KiwiLean.S0005.Jet
open MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} (o : Observations Ω)

theorem rho_up (a : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    rho o ω * o.A a.up ω = o.A a ω := by
  have n : (‖o.Z ω‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  simp only [rho,Observations.A,Mode.H,Mode.up,harmonic,Nat.mul_add,Nat.mul_one,pow_add]
  field_simp

theorem rho_product (a i : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    rho o ω * (o.A a.up ω * o.A i.up ω) = o.A (a.join i) ω := by
  rw [←mul_assoc,rho_up _ _ _ nz,Observations.A,Observations.A,Mode.H_mul _ _ nz]
  rw [show a.plus i.up = a.join i by simp [Mode.plus,Mode.up,Mode.join,add_assoc]]
  rfl

def X (a : Mode) (ω : Ω) : Jet where
  val := o.A a.up ω
  rad := (2*a.p+2:ℂ) * o.A a.up ω
  ang := a.k * o.A a.up ω
  drift := a.lap * o.A a ω - (a.p+1:ℂ) * o.A a.up ω

def Y (i : Mode) (ω : Ω) : Jet :=
  ⟨o.U i ω,0,0,o.A i ω - (i.p+1:ℂ)*o.U i ω⟩

def C (i : Mode) (ω : Ω) : Jet where
  val := o.M i ω
  rad := (X o i ω).rad / i.scale
  ang := (X o i ω).ang / i.scale
  drift := -(i.p+1:ℂ) * o.M i ω

def P (i j : Mode) (ω : Ω) : Jet where
  val := o.residual i j ω
  rad := (C o i ω).rad * o.M j ω + o.M i ω * (C o j ω).rad
  ang := (C o i ω).ang * o.M j ω + o.M i ω * (C o j ω).ang
  drift := -(i.p+j.p+2:ℂ) * o.residual i j ω

theorem valid_X (a : Mode) : Valid o (X o a) := by
  apply (Valid.up a []).congr
  intro ω nz
  have t := rho_up o a ω nz
  simp only [mono,X,prod,List.map_nil,List.prod_nil,mul_one,varD,
    show a.up.p = a.p + 1 from rfl,show a.up.k = a.k from rfl,Nat.cast_add,Nat.cast_one]
  rw [←t]
  unfold Mode.lap
  push_cast
  congr 1 <;> ring

theorem valid_Y (i : Mode) : Valid o (Y o i) := by
  apply (Valid.unit [i]).congr
  intro ω _
  have t : o.A Mode.unit ω = 1 := Mode.unit_H _
  simp [mono,t,prod,varD,Y,show Mode.unit.p = 0 from rfl,show Mode.unit.k = 0 from rfl]

theorem valid_C (i : Mode) : Valid o (C o i) := by
  apply (((valid_X o i).add ((valid_Y o i).mul (-i.lap : ℂ))).mul (i.scale : ℂ)⁻¹).congr
  intro ω _
  simp only [C,X,Y,plus,scale,Observations.M,div_eq_mul_inv]
  congr 1 <;> ring

theorem cross_XC (a i : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    cross o (X o a) (C o i) ω = a.mixed i * o.A (a.join i) ω := by
  rw [←rho_product o a i ω nz]
  simp only [cross,C,X,Mode.mixed,Mode.grad]
  push_cast
  ring

theorem cross_CC (i j : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    cross o (C o i) (C o j) ω = i.link j * o.A (i.join j) ω := by
  rw [←rho_product o i j ω nz]
  simp only [cross,C,X,Mode.link,Mode.grad]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem valid_P (i j : Mode) : Valid o (P o i j) := by
  apply (((valid_C o i).times_valid (valid_C o j)).add
    ((valid_Y o (i.join j)).mul (-i.link j : ℂ))).congr
  intro ω nz
  simp only [plus,times,scale,cross_CC _ _ _ _ nz]
  simp only [P,C,Y,Observations.residual,show (i.join j).p = i.p+j.p+1 from rfl,
    Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring

theorem cross_XCC (a i j : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    cross o (X o a) (times o (C o i) (C o j)) ω =
      a.mixed i * o.A (a.join i) ω * o.M j ω +
      a.mixed j * o.A (a.join j) ω * o.M i ω := by
  rw [←cross_XC _ _ _ _ nz,←cross_XC _ _ _ _ nz]
  simp only [cross,times,show ∀ m, (C o m ω).val = o.M m ω from fun _ => rfl]
  ring

theorem cross_PP (i j k l : Mode) (ω : Ω) (nz : o.Z ω ≠ 0) :
    cross o (P o i j) (P o k l) ω =
      i.link k * (o.A (i.join k) ω * o.M j ω * o.M l ω) +
      i.link l * (o.A (i.join l) ω * o.M j ω * o.M k ω) +
      j.link k * (o.A (j.join k) ω * o.M i ω * o.M l ω) +
      j.link l * (o.A (j.join l) ω * o.M i ω * o.M k ω) := by
  simp only [←mul_assoc,←cross_CC _ _ _ _ nz]
  simp only [cross,P]
  ring

end KiwiLean.S0005.Jet
#print axioms KiwiLean.S0005.Jet.valid_P
#print axioms KiwiLean.S0005.Jet.cross_PP
