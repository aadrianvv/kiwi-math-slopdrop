import KiwiLean.R404.Dec23GPSRoundedSurgery
import KiwiLean.R404.Dec23GPSGateRims

/-! Simultaneous sites in all the terminals of one and the same component,
for either direction of recolouring. A switch may lie deep inside a terminal:
only the inner edge rims, not the entire observation cells, have to be
protected from the surgical boxes. -/
noncomputable section
open Real Set Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSNetwork GPSNetwork.Overlap

private theorem rim_transfer {I:Type*} (A:I→Set Site) (a:I) {U V:Set Site}
    (lift:∀x∈innerRim (A a),∀i,∀y∈innerRim (A i),Walk U x y→Walk V x y):
    common U (fun i=>innerRim (A i))→common V (fun i=>innerRim (A i)):=by
  rintro ⟨z,_,H⟩
  obtain ⟨x,hit,go⟩:=H a
  refine ⟨x,(lift x hit a x hit (Walk.refl go.target_mem)).1,?_⟩
  intro i;obtain ⟨y,mem,W⟩:=H i
  exact ⟨y,mem,lift x hit i y mem (go.symm.trans W)⟩

theorem simultaneous_rounded {I:Type*} (A:I→Set Site) (a b:I)
    (escapes:∀k,∀x∈A a,∀y∈A b,¬(x∈A k ∧ y∈A k))
    (F:Finset Site) {r s t:ℕ} (rs:r≤s) (wide:s+1+1<t)
    (D:Set Site) (u:Config) (color want:Bool) (halo:Site→Set Site)
    (lower:∀i∈F,boxAround i r⊆halo i) (upper:∀i∈F,halo i⊆boxAround i s)
    (room:∀i∈F,boxAround i t⊆D)
    (space:∀i∈F,∀j∈F,i≠j→Disjoint (boxAround i t) (boxAround j s))
    (rim:∀k,∀x∈innerRim (A k),∀i∈F,t≤latticeDist i x)
    (armed:∀i∈F,physicalArms i t u)
    (safe:∀k∈({r,s}:Finset ℕ),∀i∈F,¬∃w:Nolin.MixedWord 5,shiftConfig i u∈Nolin.relaxedEvent w (k+1) t):
    common (coloured F ∅ r D u (fun _=>color) want) A ↔ common (stain F D u color want halo) A:=by
  rw [common_rims _ A a b escapes,common_rims (stain F D u color want halo) A a b escapes]
  have both (x:Site) (hx:x∈innerRim (A a)) (j:I) (y:Site) (hy:y∈innerRim (A j)):=
    rounded_point_cloud F rs wide D u color want halo (x:=x) (y:=y) lower upper room space
      (fun i hi=>⟨rim a x hx i hi,rim j y hy i hi⟩) armed safe
  exact ⟨rim_transfer A a (fun x hx j y hy=>(both x hx j y hy).mp),
    rim_transfer A a (fun x hx j y hy=>(both x hx j y hy).mpr)⟩

#print axioms simultaneous_rounded
end KiwiLean.R404.Triangular.GPSLocal
