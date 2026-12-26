import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Connected.Basic
import Mathlib.Logic.Function.Iterate

/-! # A finite-order return prevents disjoint separating mirrors
This argument is purely topological, and does not use a simultaneous round
metric or a linear realization of the group. In fact one positive return of
one wall point for the product of the two reflections suffices. -/
namespace KiwiLean.R405
open Set Function Topology
noncomputable section

/-- Two open, disjoint sides. The residual wall and either closed side
are connected in the weak (preconnected) sense. -/
structure SeparatingMirror (X : Type*) [TopologicalSpace X] where
  up : Set X
  down : Set X
  ou : IsOpen up
  od : IsOpen down
  apart : Disjoint up down
  exteriorUp : IsPreconnected upᶜ
  exteriorDown : IsPreconnected downᶜ
  boundaryConnected : IsPreconnected (up ∪ down)ᶜ
  reflect : X → X
  toDown : MapsTo reflect up down
  toUp : MapsTo reflect down up

namespace SeparatingMirror
variable {X : Type*} [TopologicalSpace X]
def wall (M:SeparatingMirror X) : Set X := (M.up ∪ M.down)ᶜ

/-- If the entire wall of M is inside A, reflection carries its connected
exterior strictly across into A. This is the nesting step. -/
theorem reflect_outside_to_inside (M:SeparatingMirror X) (A:Set X)
    (connected:IsPreconnected Aᶜ) (inside:M.wall⊆A) :
    MapsTo M.reflect Aᶜ A := by
  classical
  have cover : Aᶜ ⊆ M.up ∪ M.down := by
    intro x hx
    by_contra miss
    exact hx (inside miss)
  rcases IsPreconnected.subset_or_subset M.ou M.od M.apart cover connected with h|h
  · intro x hx
    by_contra outside
    exact Set.disjoint_left.mp M.apart (h outside) (M.toDown (h hx))
  · intro x hx
    by_contra outside
    exact Set.disjoint_left.mp M.apart (M.toUp (h hx)) (h outside)

omit [TopologicalSpace X] in
private theorem trapped_no_return {u:X→X} {A B:Set X} (dis:Disjoint A B)
    (go:MapsTo u Aᶜ B) {x:X} (xa:x∉A) (xb:x∉B) :
    ∀n:ℕ,(u^[n+1]) x≠x := by
  have next (z:X) (hz:z∈B):z∉A:=fun ha=>Set.disjoint_left.mp dis ha hz
  have walk (n:ℕ):(u^[n+1]) x∈B:=by
    induction n with
    | zero=> simpa using go xa
    | succ n ih=>
      rw [Function.iterate_succ_apply']
      exact go (next _ ih)
  intro n eq
  exact xb (eq ▸ walk n)

theorem mirrors_meet_of_one_return (S T:SeparatingMirror X) {x:X} (wallx:x∈S.wall)
    (returns:∃n:ℕ, ((S.reflect ∘ T.reflect)^[n+1]) x=x) :
    (S.wall∩T.wall).Nonempty := by
  classical
  by_contra no
  have inside:T.wall⊆S.up∪S.down:=by
    intro z hz
    by_contra miss
    exact no ⟨z,miss,hz⟩
  have xu:x∉S.up:=fun h=>wallx (Or.inl h)
  have xd:x∉S.down:=fun h=>wallx (Or.inr h)
  obtain ⟨n,iter⟩:=returns
  rcases IsPreconnected.subset_or_subset S.ou S.od S.apart inside T.boundaryConnected with hu|hd
  · have move:=T.reflect_outside_to_inside S.up S.exteriorUp hu
    exact trapped_no_return S.apart (S.toDown.comp move) xu xd n iter
  · have move:=T.reflect_outside_to_inside S.down S.exteriorDown hd
    exact trapped_no_return S.apart.symm (S.toUp.comp move) xd xu n iter

def transport (S:SeparatingMirror X) (k:X≃ₜ X) : SeparatingMirror X where
  up:=k.symm ⁻¹' S.up
  down:=k.symm ⁻¹' S.down
  ou:=S.ou.preimage k.symm.continuous
  od:=S.od.preimage k.symm.continuous
  apart:=Set.disjoint_left.mpr fun _ h j=>Set.disjoint_left.mp S.apart h j
  exteriorUp:=k.symm.isPreconnected_preimage.mpr S.exteriorUp
  exteriorDown:=k.symm.isPreconnected_preimage.mpr S.exteriorDown
  boundaryConnected:=k.symm.isPreconnected_preimage.mpr S.boundaryConnected
  reflect:=k ∘ S.reflect ∘ k.symm
  toDown:=by
    intro z hz
    change k.symm (k (S.reflect (k.symm z)))∈S.down
    rw [k.symm_apply_apply]
    exact S.toDown hz
  toUp:=by
    intro z hz
    change k.symm (k (S.reflect (k.symm z)))∈S.up
    rw [k.symm_apply_apply]
    exact S.toUp hz

/-- The actual k-translate meets the original mirror, even when k is only
a homeomorphism. The return is for the literal product of the reflections. -/
theorem intersects_translate (S:SeparatingMirror X) (k:X≃ₜ X) {x:X} (hx:x∈S.wall)
    (returns:∃n:ℕ, ((S.reflect ∘ k ∘ S.reflect ∘ k.symm)^[n+1]) x=x) :
    ∃v:X,v∈S.wall ∧ k v∈S.wall := by
  obtain ⟨z,here,other⟩:=S.mirrors_meet_of_one_return (S.transport k) hx returns
  exact ⟨k.symm z,other,by simpa only [k.apply_symm_apply] using here⟩

#print axioms reflect_outside_to_inside
#print axioms mirrors_meet_of_one_return
#print axioms intersects_translate
end SeparatingMirror
end
end KiwiLean.R405
