import KiwiLean.R007.MarkedSwitch
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Sqrt
/-! An injection from two successful conjugate comparisons in a common
Durfee-side and first-wing-mass bin to one ordered pair of comparable
partitions of the original size. The inverse recovers all four wings.
No independence after fixing the size and no Gaussian limit is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

abbrev BinKey (n:ℕ):=Fin (Nat.sqrt n+1) × Fin (n+1)
abbrev Bin (n:ℕ) (i:BinKey n):={v:Fiber n i.1.val // Prior v ∧ arrayMass v.val.1=i.2.val}
abbrev Stripes (n:ℕ):=Σ i:BinKey n,Bin n i × Bin n i
abbrev Ordered (n:ℕ):={z:atArea n × atArea n // Dominates z.1.val.shape z.2.val.shape}

def splice {d:ℕ} (a b:ArrayPair d):ArrayPair d × ArrayPair d:=((a.2,b.1),(a.1,b.2))
def unsplice {d:ℕ} (x y:ArrayPair d):ArrayPair d × ArrayPair d:=((y.1,x.1),(x.2,y.2))
theorem splice_inv {d:ℕ} (a b:ArrayPair d):
    unsplice (splice a b).1 (splice a b).2 = (a,b) := rfl

theorem splice_sizes {d n:ℕ} (a b:ArrayPair d)
    (pa:sizeOfArrays d a=n) (pb:sizeOfArrays d b=n) (eq:arrayMass a.1=arrayMass b.1):
    sizeOfArrays d (splice a b).1=n ∧ sizeOfArrays d (splice a b).2=n := by
  change d^2+arrayMass a.2+arrayMass b.1=n ∧ d^2+arrayMass a.1+arrayMass b.2=n
  unfold sizeOfArrays at pa pb
  omega

theorem splice_dominates {d n:ℕ} (a b:ArrayPair d) (pa:sizeOfArrays d a=n)
    (pb:sizeOfArrays d b=n) (eq:arrayMass a.1=arrayMass b.1)
    (ha:gapTests (fun _=>0) ⟨d,a⟩) (hb:gapTests (fun _=>0) ⟨d,b⟩):
    Dominates (DurfeeCode.mk d (splice a b).1).shape (DurfeeCode.mk d (splice a b).2).shape := by
  have E:=splice_sizes a b pa pb eq
  apply (pair_array_comparison (DurfeeCode.mk d (splice a b).1) (DurfeeCode.mk d (splice a b).2) (E.1.trans E.2.symm)).mpr
  constructor
  · intro k hk
    have H:k≤d:=by simpa using hk
    simpa [DurfeeCode.rowTest,splice,H] using Nat.add_le_add_left (show cappedMass k a.1≤cappedMass k a.2 by simpa using ha k H) (k*d)
  · intro k hk
    have H:k≤d:=by simpa using hk
    simpa [DurfeeCode.colTest,splice,H] using Nat.add_le_add_left (show cappedMass k b.1≤cappedMass k b.2 by simpa using hb k H) (k*d)

def matchPairs {n:ℕ} (z:Stripes n):Ordered n :=
  let v:=z.2.1
  let w:=z.2.2
  let p:=splice v.val.val w.val.val
  let eq:=v.property.2.trans w.property.2.symm
  let E:=splice_sizes v.val.val w.val.val v.val.property w.val.property eq
  ⟨(⟨⟨z.1.1.val,p.1⟩,E.1⟩,⟨⟨z.1.1.val,p.2⟩,E.2⟩),
    splice_dominates v.val.val w.val.val v.val.property w.val.property eq v.property.1 w.property.1⟩

theorem matchPairs_injective (n:ℕ):Function.Injective (@matchPairs n) := by
  rintro ⟨⟨d,u⟩,a,b⟩ ⟨⟨e,v⟩,c,f⟩ H
  have hd:=congrArg (fun z:Ordered n=>z.val.1.val.d) H
  have agreed:d=e:=Fin.ext hd
  subst e
  have A:=code_mk_injective d.val (congrArg (fun z:Ordered n=>z.val.1.val) H)
  have B:=code_mk_injective d.val (congrArg (fun z:Ordered n=>z.val.2.val) H)
  change (splice a.val.val b.val.val).1=(splice c.val.val f.val.val).1 at A
  change (splice a.val.val b.val.val).2=(splice c.val.val f.val.val).2 at B
  have P:=congrArg (fun z:ArrayPair d.val×ArrayPair d.val=>unsplice z.1 z.2) (Prod.ext A B)
  change (a.val.val,b.val.val)=(c.val.val,f.val.val) at P
  have h₁:=congrArg Prod.fst P
  have h₂:=congrArg Prod.snd P
  have uv:u=v:=Fin.ext (a.property.2.symm.trans ((congrArg (fun x:ArrayPair d.val=>arrayMass x.1) h₁).trans c.property.2))
  subst v
  have ac:a=c:=Subtype.ext (Subtype.ext h₁)
  have bf:b=f:=Subtype.ext (Subtype.ext h₂)
  subst c;subst f;rfl

/-- Literal sum of squared bin populations; not a claim that the
image exhausts the set of all ordered comparable pairs. -/
theorem sum_squared_bins (n:ℕ):
    (∑i:BinKey n,(Nat.card (Bin n i))^2)≤Nat.card (Ordered n) := by
  classical
  let : Finite (atArea n):=Set.finite_coe_iff.mpr (finite_atArea n)
  have H:=Nat.card_le_card_of_injective _ (matchPairs_injective n)
  change Nat.card (Σi:BinKey n,Bin n i × Bin n i)≤_ at H
  simpa only [Nat.card_sigma,Nat.card_prod,pow_two] using H

#print axioms splice_dominates
#print axioms sum_squared_bins
end KiwiLean.R007.Switch

