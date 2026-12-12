module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveFacetCount

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set
open scoped Classical BigOperators

theorem baseScore_indicators {E : Type*} [Fintype E] (w : E→ℝ) (A : Set E) :
    baseScore w A = (Fintype.linearCombination ℚ w) (fun i=>if i∈A then (1:ℚ) else 0) := by
  classical
  unfold baseScore
  rw [Fintype.linearCombination_apply]
  have H (i : E) : (if i∈A then (1:ℚ) else 0) • w i = if i∈A then w i else 0 := by split <;> simp
  simp only [H,←Finset.sum_filter]
  congr 1
  ext i
  simp

theorem baseScore_injective_linIndependent {E : Type*} [Fintype E] (w : E→ℝ)
    (hw : LinearIndependent ℚ w) : Function.Injective (baseScore w) := by
  intro A B he
  rw [baseScore_indicators,baseScore_indicators] at he
  have K := hw.fintypeLinearCombination_injective he
  ext x
  have J := congrFun K x
  by_cases a : x∈A <;> by_cases b : x∈B <;> simp_all

theorem baseScore_chart_eq_image {E F : Type*} [Finite F] [Finite E] (f : F→E)
    (hf : Function.Injective f) (w : E→ℝ) (A : Set F) :
    baseScore (w ∘ f) A = baseScore w (f '' A) := by
  classical
  unfold baseScore
  have K : (Set.toFinite (f '' A)).toFinset = (Set.toFinite A).toFinset.map ⟨f,hf⟩ := by
    ext x; simp [Finset.mem_map,Function.Embedding.coeFn_mk]
  rw [K,Finset.sum_map]
  rfl

#print axioms baseScore_injective_linIndependent
end KiwiLean.Speyer.Structure.Cells
