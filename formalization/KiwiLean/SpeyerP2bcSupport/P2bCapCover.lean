module

public import KiwiLean.SpeyerP2bcSupport.P2bCapExact

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Matroid Set
open scoped Classical BigOperators

theorem specialized_or_positive_cap {E : Type} [Fintype E]
    (N : Matroid E) (C : Set E→Prop) (cut : ModularCutAxioms (zRank N) C)
    (x : E→ℝ) (p : ℝ) (hAll : C (univ : Set E))
    (hr : ∀ F, subsetMass x F≤zRank N F) (hp : p≤1)
    (ht : subsetMass x univ+p=zRank N univ) :
    withMarkCoordinate x p∈matroidBasePolytope (capMarkMatroid N C cut) ∨
    ∃ F, C F ∧ F≠univ ∧ 0 < capValue (zRank N) (subsetMass x) p F ∧
      freeCapRegion (zRank N) C (subsetMass x) p F := by
  classical
  by_cases H : ∀ F, C F → capValue (zRank N) (subsetMass x) p F≤0
  · exact Or.inl ((zeroCapRegion_iff_specialized_polytope N C cut x p hAll hr hp ht).mp H)
  · push Not at H
    obtain ⟨G,hG,Gpos⟩ := H
    let W := (Finset.univ : Finset (Set E)).filter C
    have hg : G∈W := by simp [W,hG]
    obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image W (capValue (zRank N) (subsetMass x) p) ⟨G,hg⟩
    have hPos := Gpos.trans_le (hmax G hg)
    refine Or.inr ⟨F,(Finset.mem_filter.mp hF).2,?_,hPos,?_⟩
    · rintro rfl
      unfold capValue at hPos
      linarith
    · intro U hU
      exact hmax U (by simp [W,hU])

#print axioms specialized_or_positive_cap
end KiwiLean.Speyer.Structure.Penultimate
