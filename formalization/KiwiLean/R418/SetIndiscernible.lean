import KiwiLean.R418.FinitePalette
import Mathlib.Data.Fintype.EquivFin

/-! Unordered finite tuple indiscernibility of an actual set of real points. -/
namespace KiwiLean.R418.CanonicalLayers
variable {α:Type*}
def SetIndiscernible (G:Subgroup (Equiv.Perm α)) (A:Set α) (D:Finset α):Prop :=
  ∀n,∀p q:Fin n↪A,MatchOrbit G D (Subtype.val∘p) (Subtype.val∘q)

theorem set_indisc_index {G:Subgroup (Equiv.Perm α)} {A:Set α} {D:Finset α}
    (ind:SetIndiscernible G A D) {T:Type*} [Fintype T] (f h:T↪A):
    MatchOrbit G D (Subtype.val∘f) (Subtype.val∘h) := by
  let e:=Fintype.equivFin T
  have m:=ind _ (e.symm.toEmbedding.trans f) (e.symm.toEmbedding.trans h)
  obtain ⟨g,hg,fix,move⟩:=m
  exact ⟨g,hg,fix,fun i=>by simpa only [Function.comp_apply,Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply,e.symm_apply_apply] using move (e i)⟩

#print axioms set_indisc_index
end KiwiLean.R418.CanonicalLayers
