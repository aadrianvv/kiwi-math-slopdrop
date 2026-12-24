import KiwiLean.S0005.AxisRaw

/-! S0005. A scalar angular product rule for the scaled generator at time one.
The four coordinates of a jet are a value, radial Euler derivative,
angular Fourier multiplier and drift. The drift includes subtraction
of the scaling degree. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open MeasureTheory
set_option autoImplicit false

structure Jet where
  val : ℂ
  rad : ℂ
  ang : ℂ
  drift : ℂ

namespace Jet

variable {Ω : Type*} (o : Data Ω) (d : ℕ)

def rho (ω : Ω) : ℂ := (o.R ω:ℂ)⁻¹

def generator (d : ℕ) (a : Mode) (x : ℝ) : ℂ :=
  ((2*a.p:ℂ)*(2*a.p+d-2) - (d-1:ℂ) * a.k * Complex.I * x -
    (a.k:ℂ)^2 * weight x) / 2

def varD : List Factor → Ω → ℂ
  | [], _ => 0
  | i :: I, ω => (o.endpoint i.1 i.2 ω - ((i.2.p:ℂ)+1) * o.occ i.1 i.2 ω) * prod o I ω +
      o.occ i.1 i.2 ω * varD I ω

def mono (a : Mode) (I : List Factor) (ω : Ω) : Jet where
  val := o.A a ω * prod o I ω
  rad := 2 * a.p * (o.A a ω * prod o I ω)
  ang := a.k * (o.A a ω * prod o I ω)
  drift := (generator d a (o.x ω) * rho o ω - a.p) * (o.A a ω * prod o I ω)
    + o.A a ω * varD o I ω

def cross (x y : Ω → Jet) (ω : Ω) : ℂ :=
  rho o ω * ((x ω).rad * (y ω).rad - weight (o.x ω) * (x ω).ang * (y ω).ang)

def times (x y : Ω → Jet) (ω : Ω) : Jet where
  val := (x ω).val * (y ω).val
  rad := (x ω).rad * (y ω).val + (x ω).val * (y ω).rad
  ang := (x ω).ang * (y ω).val + (x ω).val * (y ω).ang
  drift := (x ω).drift * (y ω).val + (x ω).val * (y ω).drift + cross o x y ω

def plus (x y : Ω → Jet) (ω : Ω) : Jet :=
  ⟨(x ω).val + (y ω).val,(x ω).rad + (y ω).rad,(x ω).ang + (y ω).ang,
    (x ω).drift + (y ω).drift⟩

def scale (c : ℂ) (x : Ω → Jet) (ω : Ω) : Jet :=
  ⟨c * (x ω).val,c * (x ω).rad,c * (x ω).ang,c * (x ω).drift⟩

inductive Valid : (Ω → Jet) → Prop
  | unit (I : List Factor) : Valid (mono o d Mode.unit I)
  | up (a : Mode) (I : List Factor) : Valid (mono o d a.up I)
  | add {x y : Ω → Jet} : Valid x → Valid y → Valid (plus x y)
  | mul {x : Ω → Jet} (c : ℂ) : Valid x → Valid (scale c x)
  | congr {x y : Ω → Jet} : Valid x → (∀ ω, o.R ω ≠ 0 → x ω = y ω) → Valid y

theorem varD_append (I J : List Factor) (ω : Ω) :
    varD o (I++J) ω = varD o I ω * prod o J ω + prod o I ω * varD o J ω := by
  induction I with
  | nil => simp [varD,prod]
  | cons i I ih =>
    rw [List.cons_append,varD,ih,varD,prod,prod,prod,prod, List.map_append,List.prod_append,
      List.map_cons,List.prod_cons]
    ring

private theorem times_mono (d : ℕ) (a b : Mode) (I J : List Factor) (ω : Ω) (_nz : o.R ω ≠ 0) :
    times o (mono o d a I) (mono o d b J) ω = mono o d (a.plus b) (I++J) ω := by
  have p : prod o (I++J) ω = prod o I ω * prod o J ω := by
    simp [prod]
  have e : o.A (a.plus b) ω = o.A a ω * o.A b ω := (o.A_mul a b ω).symm
  simp only [times,cross,mono,p,e,varD_append]
  simp only [generator,Mode.plus,Nat.cast_add,Int.cast_add]
  congr 1 <;> ring

private theorem comm (x y : Ω → Jet) (ω : Ω) : times o x y ω = times o y x ω := by
  simp only [times,cross]
  congr 1 <;> ring

private theorem distrib (x y z : Ω → Jet) (ω : Ω) :
    plus (times o x y) (times o x z) ω = times o x (plus y z) ω := by
  simp only [times,cross,plus]
  congr 1 <;> ring

private theorem scalar (c : ℂ) (x y : Ω → Jet) (ω : Ω) :
    scale c (times o x y) ω = times o x (scale c y) ω := by
  simp only [times,cross,scale]
  congr 1 <;> ring

private theorem transport {x y z : Ω → Jet} (ω : Ω) (eq : y ω = z ω) :
    times o x y ω = times o x z ω := by
  simp only [times,cross,eq]

namespace Valid
variable {o d} {x y : Ω → Jet}

private theorem right (u : ∀ I, Valid o d (times o x (mono o d Mode.unit I)))
    (f : ∀ (a : Mode) I, Valid o d (times o x (mono o d a.up I))) (v : Valid o d y) :
    Valid o d (times o x y) := by
  induction v with
  | unit I => exact u I
  | up a I => exact f a I
  | add _ _ p q => exact (p.add q).congr (fun ω _ => distrib ..)
  | mul c _ p => exact (p.mul c).congr (fun ω _ => scalar ..)
  | congr _ e p => exact p.congr (fun ω nz => transport o ω (e ω nz))

private theorem unit_times (I : List Factor) (v : Valid o d y) :
    Valid o d (times o (mono o d Mode.unit I) y) := by
  apply right _ _ v
  · intro J
    exact (Valid.unit (I++J)).congr (fun ω nz => (times_mono o d .unit .unit I J ω nz).symm)
  intro b J
  apply (Valid.up b (I++J)).congr
  intro ω nz
  rw [times_mono _ _ _ _ _ _ _ nz,show Mode.unit.plus b.up = b.up by simp [Mode.unit,Mode.plus]]

private theorem up_times (a : Mode) (I : List Factor) (v : Valid o d y) :
    Valid o d (times o (mono o d a.up I) y) := by
  apply right _ _ v
  · intro J
    apply (Valid.up a (I++J)).congr
    intro ω nz
    rw [times_mono _ _ _ _ _ _ _ nz,show a.up.plus .unit = a.up by simp [Mode.unit,Mode.plus]]
  intro b J
  apply (Valid.up (a.join b) (I++J)).congr
  intro ω nz
  rw [times_mono _ _ _ _ _ _ _ nz,show a.up.plus b.up = (a.join b).up by
    simp [Mode.up,Mode.plus,Mode.join]; omega]

theorem times_valid (u : Valid o d x) (v : Valid o d y) : Valid o d (times o x y) := by
  refine right (fun I => (unit_times I u).congr (fun _ _ => comm ..))
    (fun a I => (up_times a I u).congr (fun _ _ => comm ..)) v

end Valid

variable [MeasurableSpace Ω] (μ : Measure Ω)

def Centered (x : Ω → Jet) :=
  Integrable (fun ω => (x ω).drift) μ ∧ (∫ ω, (x ω).drift ∂μ) = 0

end Jet

open Jet
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {o : Data Ω}

/-- The two raw tests are an occupation monomial, and such a
monomial multiplied by a positive radial power at the endpoint. -/
structure RawDynkin (μ : Measure Ω) (o : Data Ω) (d : ℕ) : Prop extends Regular μ o where
  nonzero : ∀ᵐ ω ∂μ, o.R ω ≠ 0
  unit : ∀ I, Centered μ (mono o d Mode.unit I)
  up : ∀ (a : Mode) I, Centered μ (mono o d a.up I)

theorem RawDynkin.centered {d : ℕ} (h : RawDynkin μ o d) {x : Ω → Jet} (v : Valid o d x) :
    Centered μ x := by
  induction v with
  | unit I => exact h.unit I
  | up a I => exact h.up a I
  | add _ _ p q =>
    exact ⟨p.1.add q.1,(integral_add p.1 q.1).trans (by rw [p.2,q.2,add_zero])⟩
  | mul c _ p =>
    exact ⟨p.1.const_mul c,(integral_const_mul c _).trans (by rw [p.2,mul_zero])⟩
  | congr _ e p =>
    have eq := h.nonzero.mono (fun ω nz => congrArg drift (e ω nz))
    exact ⟨p.1.congr eq,(integral_congr_ae eq).symm.trans p.2⟩

#print axioms Jet.Valid.times_valid
#print axioms RawDynkin.centered
end KiwiLean.S0005.Axis
