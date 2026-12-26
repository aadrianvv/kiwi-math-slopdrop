import KiwiLean.R007.MarkMultiplicity
import KiwiLean.R007.BoltzmannFibers
/-! Multiplicity divided out using the *exact* geometric-wing atom
on the specified area and side. Bad sets can then be enlarged to
unconditioned occupancy tails; no independence on rare events. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal

def fiberAtom (q:Tilt) (n d:ℕ):ℝ:=(sideFactor q d)^2*(q:ℝ)^(n-d^2)
theorem atom_positive (q:Tilt) (n d:ℕ):0<fiberAtom q n d :=
  mul_pos (pow_pos (sideFactor_pos q d) 2) (pow_pos q.property.1 _)

theorem fiber_atom_real (q:Tilt) (n d:ℕ) (v:Fiber n d):
    (pairLaw q d).real {v.val}=fiberAtom q n d := by
  have H:=v.property
  change d^2+arrayMass v.val.1+arrayMass v.val.2=n at H
  rw [pairLaw_atom,show arrayMass v.val.1+arrayMass v.val.2=n-d^2 by omega]
  rfl

def eventAt (n d:ℕ) (p:Fiber n d→Prop):Set (ArrayPair d):=
  Set.range fun v:{v:Fiber n d // p v}=>v.val.val

theorem eventAt_mass (q:Tilt) (n d:ℕ) (p:Fiber n d→Prop):
    (pairLaw q d).real (eventAt n d p)=(Nat.card {v:Fiber n d // p v}:ℝ)*fiberAtom q n d := by
  classical
  let A:={v:Fiber n d // p v}
  let : Fintype A:=Fintype.ofFinite _
  let f:A→ArrayPair d:=fun v=>v.val.val
  have inj:Function.Injective f:=fun x y h=>Subtype.ext (Subtype.ext h)
  let s:Finset (ArrayPair d):=Finset.univ.image f
  have E:(s:Set (ArrayPair d))=eventAt n d p:=by ext v;simp [s,eventAt,f,A]
  have C:s.card=Nat.card {v:Fiber n d // p v}:=by
    change (Finset.univ.image f).card=Nat.card A
    rw [card_image_of_injective _ inj,card_univ,Nat.card_eq_fintype_card]
  have H:=finite_constant_atoms (pairLaw q d) (ENNReal.ofReal (fiberAtom q n d)) s (by
    intro v hv
    obtain ⟨x,_,rfl⟩:=mem_image.mp hv
    change pairLaw q d {x.val.val}=_
    rw [←fiber_atom_real q n d x.val,ofReal_measureReal (measure_ne_top _ _)])
  rw [←E,measureReal_def,H,C,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal (atom_positive q n d).le]

theorem failures_card {A:Type*} [Fintype A] (C:A→Prop):
    failures C=Nat.card {x:A // C x} := by
  classical
  simp [failures,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem joint_fiber_estimate (q:Tilt) (n d t lo hi:ℕ):
    let μ:=pairLaw q d
    let badX:=(fun v:ConjAt n d=>numberMarks v.val.val.1 t<lo)
    let badY:=(fun v:MarginAt n d t=>hi<numberMarks v.val.val.2 t)
    (lo:ℝ)*μ.real (eventAt n d Prior) ≤
      (hi:ℝ)*μ.real (eventAt n d (Robust t))+
      (lo:ℝ)*(Nat.card {v:ConjAt n d // badX v}:ℝ)*fiberAtom q n d+
      (d:ℝ)*(Nat.card {v:MarginAt n d t // badY v}:ℝ)*fiberAtom q n d := by
  classical
  intro μ pX pY
  let : Fintype (ConjAt n d):=Fintype.ofFinite _
  let : Fintype (MarginAt n d t):=Fintype.ofFinite _
  have K:=finite_mark_estimate n d t lo hi
  simp_rw [failures_card] at K
  change _*(pairLaw q d).real _≤_*(pairLaw q d).real _+_+_
  rw [eventAt_mass,eventAt_mass]
  have R: (lo:ℝ)*(Nat.card (ConjAt n d):ℝ) ≤
      (hi:ℝ)*(Nat.card (MarginAt n d t):ℝ)+
      (lo:ℝ)*(Nat.card {v:ConjAt n d // pX v}:ℝ)+
      (d:ℝ)*(Nat.card {v:MarginAt n d t // pY v}:ℝ):=by exact_mod_cast K
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right R (atom_positive q n d).le

#print axioms joint_fiber_estimate
end KiwiLean.R007.Switch

