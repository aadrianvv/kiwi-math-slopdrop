import KiwiLean.R404.RingSignedSpareBasic
/-! # Exact two-colour gate, before taking its probability -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shore
open Set MeasureTheory KiwiLean.R398.Arm
open KiwiLean.R398 (flipColors)
open scoped Classical
theorem rough_anchor_or_signed_spare {A C B:Set Config}
    (gate:∀ω,ω∈A→flipColors ω∈A→flipColors ω∈B ∨ ω∈disjointColorOccurrence A C):
    let E:=disjointColorOccurrence A C∩(flipColors ⁻¹' A)
    A∩(flipColors ⁻¹' A)⊆(B∩(flipColors ⁻¹' B))∪(E∪(flipColors ⁻¹' E)):=by
  dsimp only
  rintro ω ⟨o,d⟩
  rcases gate ω o d with black|loss
  case inr=>exact .inr (.inl ⟨loss,d⟩)
  have both:flipColors (flipColors ω)∈A:=(rim_flip_involutive ω).symm ▸ o
  rcases gate (flipColors ω) d both with white|loss
  · exact .inl ⟨(rim_flip_involutive ω) ▸ white,black⟩
  exact .inr (.inr ⟨loss,both⟩)
#print axioms rough_anchor_or_signed_spare
end KiwiLean.R404.Triangular.Shore
