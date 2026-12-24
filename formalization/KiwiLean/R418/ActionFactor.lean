import KiwiLean.R418.ModelTupleOrders

/-! A true onto equivariant factor. No action surjectivity (the genuine quotient image
need only be dense) or compatible section is necessary for pulling back a finite test. -/
namespace KiwiLean.R418.CanonicalLayers
universe u
variable {α β γ:Type u}

def Factor (G:Subgroup (Equiv.Perm α)) (Q:Subgroup (Equiv.Perm β)) : Prop :=
  ∃ (π:α→β) (ρ:G→*Q), Function.Surjective π ∧ ∀g:G,∀x,π (g.val x)=(ρ g).val (π x)

theorem Factor.refl (G:Subgroup (Equiv.Perm α)):Factor G G :=
  ⟨id,MonoidHom.id _,Function.surjective_id,fun _ _=>rfl⟩

theorem Factor.trans {G:Subgroup (Equiv.Perm α)} {Q:Subgroup (Equiv.Perm β)} {U:Subgroup (Equiv.Perm γ)}
    (a:Factor G Q) (b:Factor Q U):Factor G U := by
  obtain ⟨π,ρ,onto,comm⟩:=a
  obtain ⟨π',ρ',onto',comm'⟩:=b
  exact ⟨π'∘π,ρ'.comp ρ,onto'.comp onto,fun g x=>(congrArg π' (comm g x)).trans (comm' (ρ g) _)⟩

end KiwiLean.R418.CanonicalLayers
