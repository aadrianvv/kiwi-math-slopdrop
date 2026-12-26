import KiwiLean.R007.MarkedSwitch
/-! Appending a single bottom row of length one increases the true
row-vs-conjugate gap by exactly one at every positive tested rank.
In particular the raw number of conjugate-dominated ordinary
partitions is nondecreasing (also between even and odd sizes). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset YoungDiagram

abbrev GoodCode (n:ℕ):={z:atArea n // gapTests (fun _=>0) z.val}
def extendWing {d:ℕ} (p:0<d) (v:ArrayPair d):ArrayPair d:=(v.1,inc ⟨0,p⟩ 1 v.2)

theorem extended_area {d:ℕ} (p:0<d) (v:ArrayPair d):
    sizeOfArrays d (extendWing p v)=sizeOfArrays d v+1 := by
  change d^2+(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*inc ⟨0,p⟩ 1 v.2 i)=
    d^2+(∑i:Fin d,(i.val+1)*v.1 i)+(∑i:Fin d,(i.val+1)*v.2 i)+1
  rw [weighted_inc];simp [Nat.add_assoc]

theorem extended_shift {d:ℕ} (p:0<d) (v:ArrayPair d) (k:ℕ):
    cappedMass k (extendWing p v).2=cappedMass k v.2+min k 1 := by
  simpa only [extendWing,cappedMass,Nat.zero_add,Nat.mul_one] using weighted_inc (⟨0,p⟩:Fin d) 1 v.2 (fun i=>min k (i.val+1))

theorem positive_side {n:ℕ} (pn:0<n) (x:atArea n):0<x.val.d := by
  rcases x with ⟨⟨d,v⟩,h⟩
  change sizeOfArrays d v=n at h
  cases d with
  | zero =>
    exfalso
    have H : n=0:=by simpa [sizeOfArrays,arrayMass] using h.symm
    omega
  | succ=>exact Nat.zero_lt_succ _

def increase {n:ℕ} (pn:0<n) (z:GoodCode n):GoodCode (n+1) :=
  let v:=z.val.val
  let hv:=positive_side pn z.val
  let w:DurfeeCode:=⟨v.d,extendWing hv v.counts⟩
  ⟨⟨w,by change sizeOfArrays v.d (extendWing hv v.counts)=n+1;
          rw [extended_area];exact congrArg (·+1) z.val.property⟩,by
    intro k hk
    have H:=z.property k hk
    change cappedMass k v.counts.1+0≤cappedMass k (extendWing hv v.counts).2
    rw [extended_shift]
    exact H.trans (Nat.le_add_right _ _)⟩

theorem increase_injective {n:ℕ} (pn:0<n):Function.Injective (increase pn):=by
  rintro ⟨⟨⟨d,v⟩,hv⟩,pv⟩ ⟨⟨⟨e,w⟩,hw⟩,pw⟩ H
  have E:=congrArg (fun z:GoodCode (n+1)=>z.val.val.d) H
  change d=e at E;subst e
  have F:=congrArg (fun z:GoodCode (n+1)=>z.val.val) H
  have F':=code_mk_injective d F
  have dpos:0<d:=positive_side pn ⟨⟨d,v⟩,hv⟩
  change extendWing dpos v=extendWing dpos w at F'
  have X:=congrArg (fun z:ArrayPair d=>z.1) F'
  change v.1=w.1 at X
  have Y:inc ⟨0,dpos⟩ 1 v.2=inc ⟨0,dpos⟩ 1 w.2:=congrArg (fun z:ArrayPair d=>z.2) F'
  have eq:v=w:=by
    apply @Prod.ext _ _ v w X
    funext j
    exact Nat.add_right_cancel (congrFun Y j)
  subst w;rfl

def pureConjugate {n:ℕ} (p:Nat.Partition n):Prop:=
  Dominates (ofPartition p.conjugate) (ofPartition p)
theorem pureConjugate_code {n:ℕ} (p:Nat.Partition n):
    pureConjugate p↔gapTests (fun _=>0) (encodePart p) := by
  have E:ofPartition p.conjugate=(ofPartition p).transpose:=by simp [Nat.Partition.conjugate]
  change Dominates (ofPartition p.conjugate) (ofPartition p)↔gapTests (fun _=>0) (encodePart p)
  rw [E,←encode_shape p,conjugate_array_comparison]
  simp [gapTests]
def conjugateEquiv (n:ℕ):{p:Nat.Partition n // pureConjugate p}≃GoodCode n:=
  (codesAtSize n).subtypeEquiv (p:=pureConjugate) (q:=fun u=>gapTests (fun _=>0) u.val) pureConjugate_code

theorem conjugate_count_step (n:ℕ) (pn:0<n):
    Nat.card {p:Nat.Partition n // pureConjugate p} ≤
      Nat.card {p:Nat.Partition (n+1) // pureConjugate p} := by
  let : Finite (atArea (n+1)):=Set.finite_coe_iff.mpr (finite_atArea _)
  rw [Nat.card_congr (conjugateEquiv n),Nat.card_congr (conjugateEquiv (n+1))]
  exact Nat.card_le_card_of_injective _ (increase_injective pn)

#print axioms extended_shift
#print axioms conjugate_count_step
end KiwiLean.R007.Switch
