import KiwiLean.R418.CutProfileBase

/-! The exact one-exception orbit profiles needed for the singleton cut
and their weaker finite-exception component form. -/
namespace KiwiLean.R418
variable {ι α : Type*} [LinearOrder ι]
/-- The order-theoretic and orbit content of a singleton BL cut. Even
finitely many omitted indices are allowed, rather than a unique cut term. -/
structure SplitProfile (G : Subgroup (Equiv.Perm α)) (I : ι → α) (y : α) where
  L : Set ι
  R : Set ι
  lower : IsLowerSet L
  upper : IsUpperSet R
  separated : Disjoint L R
  omitted : (L ∪ R)ᶜ.Finite
  same : CutProfileInvariant G I y (L ∪ R) L

/-- Actual BL supplies at most one cut term. Any index except this single
term belongs to one of the two cut parts. This strength is needed in
Lemma 2 even though finite exceptions are enough for Lemma 1. -/
def OneCutProfiles (G : Subgroup (Equiv.Perm α)) (I : ι → α) : Prop :=
  ∀ x, ∃ (C : SplitProfile G I x) (e : Option ι), ∀ j, some j ≠ e → j ∈ C.L ∪ C.R

end KiwiLean.R418
