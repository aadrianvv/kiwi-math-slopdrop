import KiwiLean.R404.TriangularPaths
/-! Uncolored graph facts for a literal exposed boundary bank and a scalar
radius. The far connector starts at the *current* radius, losing only one
tile. A branch of a deterministic chart is not part of this interface. -/
noncomputable section
namespace KiwiLean.R398.Arm
open Set KiwiLean.R404.Triangular
structure LinearWallData (V B:Set Site) (ℓ:Site→ℝ) (h s e:ℝ):Prop where
 step : ∀i∈V,∀j∈V,adjacent i j→|ℓ j-ℓ i|≤2*e
 wall : ∀a∈V∩{z|ℓ z≤s},∀v∉V,adjacent a v→a∈B
 closePort : ∀x∈V,ℓ x≤h→∃p y,Walk {i|i∈V ∧ ℓ i≤h+e} x p ∧ adjacent p y ∧ y∉V
 farPort : ∀x∈V,∃p y,Walk {i|i∈V ∧ ℓ x-e≤ℓ i} x p ∧ adjacent p y ∧ y∉V
theorem LinearWallData.farWeaken {V B:Set Site} {ℓ:Site→ℝ} {h s e:ℝ}
    (G:LinearWallData V B ℓ h s e) {x:Site}(vx:x∈V) {r:ℝ}(le:r≤ℓ x-e):
    ∃p y,Walk {i|i∈V ∧ r≤ℓ i} x p ∧ adjacent p y ∧ y∉V:=by
  obtain ⟨p,y,way,edge,out⟩:=G.farPort x vx
  refine ⟨p,y,?_,edge,out⟩
  apply way.mono
  intro i hi
  exact ⟨hi.1,le.trans hi.2⟩
#print axioms LinearWallData.farWeaken
end KiwiLean.R398.Arm
