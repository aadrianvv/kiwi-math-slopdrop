module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerShiftedConvexCut
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentCut

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set
open scoped BigOperators
variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]

def joinedLevel (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) : V×W →ₗ[ℝ] ℝ :=
  L.comp (LinearMap.fst ℝ V W) + P.comp (LinearMap.snd ℝ V W)

theorem centered_cut_atMost (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ)
    (S : Set V) (T : Set W) (hS : ∀ x∈S, l+L x=0 ∨ l+L x=1)
    (hT : ∀ y∈T, r+P y=0 ∨ r+P y=1) :
    atMost (joinedLevel L P) (1-l-r) (convexHull ℝ S ×ˢ convexHull ℝ T) =
      convexHull ℝ (atMost (joinedLevel L P) (1-l-r) (S ×ˢ T)) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,y⟩ := z
    rcases hz with ⟨⟨hx,hy⟩,h⟩
    change L x+P y≤1-l-r at h
    apply convexHull_mono _ (shifted_product_binary_cut_le L P l r hS hT hx hy (by linarith))
    rintro ⟨a,b⟩ ⟨ha,hb,H⟩
    exact ⟨⟨ha,hb⟩,show L a+P b≤1-l-r by linarith⟩
  · apply convexHull_min
    · rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,h⟩
      exact ⟨⟨subset_convexHull ℝ S ha,subset_convexHull ℝ T hb⟩,h⟩
    · exact ((convex_convexHull ℝ S).prod (convex_convexHull ℝ T)).inter
        (convex_halfSpace_le (joinedLevel L P).isLinear _)

theorem centered_cut_atLeast (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ)
    (S : Set V) (T : Set W) (hS : ∀ x∈S, l+L x=0 ∨ l+L x=1)
    (hT : ∀ y∈T, r+P y=0 ∨ r+P y=1) :
    atLeast (joinedLevel L P) (1-l-r) (convexHull ℝ S ×ˢ convexHull ℝ T) =
      convexHull ℝ (atLeast (joinedLevel L P) (1-l-r) (S ×ˢ T)) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,y⟩ := z
    rcases hz with ⟨⟨hx,hy⟩,h⟩
    change 1-l-r≤L x+P y at h
    apply convexHull_mono _ (shifted_product_binary_cut_ge L P l r hS hT hx hy (by linarith))
    rintro ⟨a,b⟩ ⟨ha,hb,H⟩
    exact ⟨⟨ha,hb⟩,show 1-l-r≤L a+P b by linarith⟩
  · apply convexHull_min
    · rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,h⟩
      exact ⟨⟨subset_convexHull ℝ S ha,subset_convexHull ℝ T hb⟩,h⟩
    · exact ((convex_convexHull ℝ S).prod (convex_convexHull ℝ T)).inter
        (convex_halfSpace_ge (joinedLevel L P).isLinear _)

theorem centered_cut_onCut (L : V →ₗ[ℝ] ℝ) (P : W →ₗ[ℝ] ℝ) (l r : ℝ)
    (S : Set V) (T : Set W) (hS : ∀ x∈S, l+L x=0 ∨ l+L x=1)
    (hT : ∀ y∈T, r+P y=0 ∨ r+P y=1) :
    onCut (joinedLevel L P) (1-l-r) (convexHull ℝ S ×ˢ convexHull ℝ T) =
      convexHull ℝ (onCut (joinedLevel L P) (1-l-r) (S ×ˢ T)) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨x,y⟩ := z
    rcases hz with ⟨⟨hx,hy⟩,h⟩
    change L x+P y=1-l-r at h
    apply convexHull_mono _ (shifted_product_binary_cut_eq L P l r hS hT hx hy (by linarith))
    rintro ⟨a,b⟩ ⟨ha,hb,H⟩
    exact ⟨⟨ha,hb⟩,show L a+P b=1-l-r by linarith⟩
  · apply convexHull_min
    · rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,h⟩
      exact ⟨⟨subset_convexHull ℝ S ha,subset_convexHull ℝ T hb⟩,h⟩
    · exact ((convex_convexHull ℝ S).prod (convex_convexHull ℝ T)).inter
        (convex_hyperplane (joinedLevel L P).isLinear _)

#print axioms centered_cut_atMost
#print axioms centered_cut_atLeast
#print axioms centered_cut_onCut
end KiwiLean.Speyer.Structure
