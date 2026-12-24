import KiwiLean.S0005.AxisJet

/-! S0005. The compensated homogeneous lift and its products for
a single scalar direction. -/
noncomputable section
namespace KiwiLean.S0005.Axis.Jet
open MeasureTheory
set_option autoImplicit false

variable {Ω : Type*} (o : Data Ω) (d : ℕ)

theorem rho_up (a : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    rho o ω * o.A a.up ω = o.A a ω := by
  have n : (o.R ω:ℂ) ≠ 0 := by exact_mod_cast nz
  simp only [rho,Data.A,Mode.up,pow_succ]
  field_simp

theorem rho_product (a i : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    rho o ω * (o.A a.up ω * o.A i.up ω) = o.A (a.join i) ω := by
  rw [←mul_assoc,rho_up _ _ _ nz,Data.A_mul]
  rw [show a.plus i.up = a.join i by simp [Mode.plus,Mode.up,Mode.join,add_assoc]]

theorem generator_eq (a : Mode) (ω : Ω) :
    generator d a.up (o.x ω) * o.A a ω =
      lap d a (o.A a ω) (o.endpoint .axis a ω) (o.endpoint .belt a ω) := by
  simp only [generator,lap,Data.endpoint,Test.eval,order,Mode.up]
  push_cast
  ring

def X (a : Mode) (ω : Ω) : Jet where
  val := o.A a.up ω
  rad := (2*a.p+2:ℂ) * o.A a.up ω
  ang := a.k * o.A a.up ω
  drift := lap d a (o.A a ω) (o.endpoint .axis a ω) (o.endpoint .belt a ω)
    - (a.p+1:ℂ) * o.A a.up ω

def Y (t : Test) (i : Mode) (ω : Ω) : Jet :=
  ⟨o.occ t i ω,0,0,o.endpoint t i ω - (i.p+1:ℂ)*o.occ t i ω⟩

def C (i : Mode) (ω : Ω) : Jet where
  val := o.M d i ω
  rad := (X o d i ω).rad / i.scale
  ang := (X o d i ω).ang / i.scale
  drift := -(i.p+1:ℂ) * o.M d i ω

def P (i j : Mode) (ω : Ω) : Jet where
  val := o.residual d i j ω
  rad := (C o d i ω).rad * o.M d j ω + o.M d i ω * (C o d j ω).rad
  ang := (C o d i ω).ang * o.M d j ω + o.M d i ω * (C o d j ω).ang
  drift := -(i.p+j.p+2:ℂ) * o.residual d i j ω

theorem valid_X (a : Mode) : Valid o d (X o d a) := by
  apply (Valid.up a []).congr
  intro ω nz
  simp only [mono,X,prod,List.map_nil,List.prod_nil,mul_one,varD,
    show a.up.p = a.p + 1 from rfl,show a.up.k = a.k from rfl,Nat.cast_add,Nat.cast_one]
  rw [←generator_eq,←rho_up _ a _ nz]
  congr 1 <;> ring

theorem valid_Y (t : Test) (i : Mode) : Valid o d (Y o t i) := by
  apply (Valid.unit [(t,i)]).congr
  intro ω _
  simp [mono,prod,varD,Y,generator,show Mode.unit.p = 0 from rfl,show Mode.unit.k = 0 from rfl]

theorem valid_C (i : Mode) : Valid o d (C o d i) := by
  let r := ((order i * (2*(i.p:ℝ)+d):ℝ):ℂ)/2
  let s := ((((d:ℝ)-1)*i.k:ℝ):ℂ)*Complex.I/2
  let t := (((i.k:ℝ)^2:ℝ):ℂ)/2
  apply (((((valid_X o d i).add ((valid_Y o d .one i).mul (-r))).add
    ((valid_Y o d .axis i).mul s)).add ((valid_Y o d .belt i).mul t)).mul (i.scale : ℂ)⁻¹).congr
  intro ω _
  simp only [C,X,Y,plus,scale,Data.M,Data.D,Data.occ,Data.endpoint_one,lap,
    r,s,t,div_eq_mul_inv]
  congr 1 <;> ring

theorem cross_XC (a i : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    cross o (X o d a) (C o d i) ω =
      mixed a i (o.A (a.join i) ω) (o.endpoint .belt (a.join i) ω) := by
  simp only [Data.endpoint,Test.eval,←rho_product o a i ω nz,cross,C,X,mixed,grad,order]
  push_cast
  ring

theorem cross_CC (i j : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    cross o (C o d i) (C o d j) ω =
      link i j (o.A (i.join j) ω) (o.endpoint .belt (i.join j) ω) := by
  simp only [Data.endpoint,Test.eval,←rho_product o i j ω nz,cross,C,X,link,grad,order]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem valid_P (i j : Mode) : Valid o d (P o d i j) := by
  let r := ((order i * order j:ℝ):ℂ) / (i.scale*j.scale:ℂ)
  let s := (((i.k:ℝ)*j.k:ℝ):ℂ) / (i.scale*j.scale:ℂ)
  apply ((((valid_C o d i).times_valid (valid_C o d j)).add
    ((valid_Y o d .one (i.join j)).mul (-r))).add
      ((valid_Y o d .belt (i.join j)).mul s)).congr
  intro ω nz
  simp only [plus,times,scale,cross_CC _ _ _ _ _ nz]
  simp only [P,C,Y,Data.residual,Data.bracket,Data.occ,Data.endpoint_one,link,grad,r,s,
    show (i.join j).p = i.p+j.p+1 from rfl,Nat.cast_add,Nat.cast_one]
  congr 1 <;> ring

theorem cross_XCC (a i j : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    cross o (X o d a) (times o (C o d i) (C o d j)) ω =
      mixed a i (o.A (a.join i) ω) (o.endpoint .belt (a.join i) ω) * o.M d j ω +
      mixed a j (o.A (a.join j) ω) (o.endpoint .belt (a.join j) ω) * o.M d i ω := by
  rw [←cross_XC _ d _ _ _ nz,←cross_XC _ d _ _ _ nz]
  simp only [cross,times,show ∀ m, (C o d m ω).val = o.M d m ω from fun _ => rfl]
  ring

theorem cross_PP (i j k l : Mode) (ω : Ω) (nz : o.R ω ≠ 0) :
    cross o (P o d i j) (P o d k l) ω =
      link i k (o.A (i.join k) ω) (o.endpoint .belt (i.join k) ω) * o.M d j ω * o.M d l ω +
      link i l (o.A (i.join l) ω) (o.endpoint .belt (i.join l) ω) * o.M d j ω * o.M d k ω +
      link j k (o.A (j.join k) ω) (o.endpoint .belt (j.join k) ω) * o.M d i ω * o.M d l ω +
      link j l (o.A (j.join l) ω) (o.endpoint .belt (j.join l) ω) * o.M d i ω * o.M d k ω := by
  simp only [←cross_CC _ d _ _ _ nz]
  simp only [cross,P]
  ring

#print axioms valid_P
#print axioms cross_PP
end KiwiLean.S0005.Axis.Jet
