import KiwiLean.S0047.TabloidWords
import TauCeti.RepresentationTheory.BaseChange

/-! A nonzero rational generator map to a complex irreducible representation identifies the
genuine characters if the scalar-extended source is irreducible too. -/
namespace KiwiLean.S0047
open scoped TensorProduct
noncomputable section

theorem scalarExtension_char_eq {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]
    (ρ : Representation ℚ G V) (σ : Representation ℂ G W) [(ρ.baseChange ℂ).IsIrreducible]
    [σ.IsIrreducible] (f : V →ₗ[ℚ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x))
    (hne : ∃ v, f v ≠ 0) : (ρ.baseChange ℂ).character = σ.character := by
  let T := scalarExtendIntertwiner ρ (ρ.baseChange ℂ) (fun g => Representation.baseChange_apply ρ g) σ f hf
  have hn : T ≠ 0 := by
    obtain ⟨v,hv⟩ := hne
    intro h
    have he := congrArg (fun t : Representation.IntertwiningMap (ρ.baseChange ℂ) σ =>
      t ((1:ℂ) ⊗ₜ[ℚ] v)) h
    change f.liftBaseChange ℂ ((1:ℂ) ⊗ₜ[ℚ] v) = 0 at he
    exact hv (by simpa only [LinearMap.liftBaseChange_one_tmul] using he)
  exact Representation.char_iso <| T.ofBijective <|
    (Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hn

#print axioms scalarExtension_char_eq
end
end KiwiLean.S0047
