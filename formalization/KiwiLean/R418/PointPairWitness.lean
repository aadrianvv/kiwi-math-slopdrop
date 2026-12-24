import KiwiLean.R418.IntrinsicAlgebraicity

/-! Decision-free criterion for a literal point swap in a genuine permutation group. -/
namespace KiwiLean.R418.CanonicalLayers
variable {α:Type*}
/-- Literal transposition, without a dependence on any chosen equality decision. -/
def SwapPair (G:Subgroup (Equiv.Perm α)) (x y:α):Prop :=
  ∃g:G,g.val x=y ∧ g.val y=x ∧ ∀t:α,t≠x→t≠y→g.val t=t

theorem swap_pair_iff [DecidableEq α] (G:Subgroup (Equiv.Perm α)) (x y:α):
    SwapPair G x y ↔ Equiv.swap x y∈G := by
  constructor
  · rintro ⟨g,hl,hr,off⟩
    have e:g.val=Equiv.swap x y:=by
      ext t
      by_cases h:t=x
      · subst t; simpa only [Equiv.swap_apply_left] using hl
      by_cases k:t=y
      · subst t; simpa only [Equiv.swap_apply_right] using hr
      rw [Equiv.swap_apply_of_ne_of_ne h k]; exact off t h k
    exact e ▸ g.property
  · intro h
    exact ⟨⟨_,h⟩,Equiv.swap_apply_left _ _,Equiv.swap_apply_right _ _,fun _ a b=>Equiv.swap_apply_of_ne_of_ne a b⟩

#print axioms swap_pair_iff
end KiwiLean.R418.CanonicalLayers
