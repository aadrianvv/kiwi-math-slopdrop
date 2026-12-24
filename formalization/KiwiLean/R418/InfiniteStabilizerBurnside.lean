import KiwiLean.R418.TwistedBurnside
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-! Passing from the actual (generally infinite) setwise stabilizer to
one finite image on positions, local decorations and ordinary colours
simultaneously. The same group is averaged for both actions: independently
choosing two finite quotient groups would not justify termwise Burnside. -/
namespace KiwiLean.R418
open Equiv MulAction

/-- Factor an action by any surjective homomorphism preserving the
actual permutations. All orbit relations, not merely their counts, agree. -/
theorem orbitRel_surjective_factor {G H : Type*} [Group G] [Group H] (X : Type*)
    [MulAction G X] [MulAction H X] (π : G→*H) (onto : Function.Surjective π)
    (commute : ∀(g:G) (x:X),(π g) • x=g • x) : orbitRel H X=orbitRel G X := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨g,rfl⟩ := onto h
    exact ⟨g,(commute _ _).symm.trans hh⟩
  · rintro ⟨g,hg⟩
    exact ⟨π g,(commute _ _).trans hg⟩

/-- Infinite group version of the twisted comparison, with no bound
on the original stabilizer and no passage to its individual cycle
images as separate groups. -/
theorem twisted_orbit_count_le_arbitrary_group {ι G : Type*} [Finite ι] [Group G]
    (σ : G→*Perm ι) (P : ι→Type*) [∀i,Finite (P i)] (c : ι→ℕ) (emb : ∀i,P i↪Fin (c i))
    [MulAction G (∀i,P i)] [MulAction G (∀i,Fin (c i))]
    (hc : ∀g i,c (σ g i)=c i)
    (htr : ∀g i,∃ τ : P i→P (σ g i), ∀x : (∀i,P i),(g • x) (σ g i)=τ (x i))
    (hord : ∀g (x : ∀i,Fin (c i)) i,((g • x) (σ g i)).val=(x i).val) :
    Nat.card (orbitRel.Quotient G (∀i,P i))≤Nat.card (orbitRel.Quotient G (∀i,Fin (c i))) := by
  classical
  let X := (i:ι)→P i
  let Y := (i:ι)→Fin (c i)
  let join : G→*Perm ι × (Perm X × Perm Y) := σ.prod ((toPermHom G X).prod (toPermHom G Y))
  let H := join.range
  let sx : H →* Perm X := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp join.range.subtype)
  let sy : H →* Perm Y := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp join.range.subtype)
  let : MulAction H X := MulAction.compHom X sx
  let : MulAction H Y := MulAction.compHom Y sy
  let pv (h : H) := h.val.1
  have mx (g : G) (x : X) : join.rangeRestrict g • x=g • x := rfl
  have my (g : G) (y : Y) : join.rangeRestrict g • y=g • y := rfl
  have relX := orbitRel_surjective_factor X join.rangeRestrict join.rangeRestrict_surjective mx
  have relY := orbitRel_surjective_factor Y join.rangeRestrict join.rangeRestrict_surjective my
  have bound : Nat.card (orbitRel.Quotient H X)≤Nat.card (orbitRel.Quotient H Y) := by
    apply twisted_orbit_count_le (G:=H) pv P c emb
    · intro h i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h; exact hc g i
    · intro h i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h
      obtain ⟨τ,hτ⟩ := htr g i
      exact ⟨τ,fun x=>hτ x⟩
    · intro h y i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h; exact hord g y i
  exact (congrArg (fun r : Setoid X=>Nat.card (Quotient r)) relX) ▸ (congrArg (fun r : Setoid Y=>Nat.card (Quotient r)) relY) ▸ bound

#print axioms twisted_orbit_count_le_arbitrary_group
end KiwiLean.R418
