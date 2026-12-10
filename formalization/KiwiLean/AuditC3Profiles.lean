module

public import KiwiLean.AuditC3Local
public import KiwiLean.AuditC3Low

@[expose] public section
namespace KiwiLean.AuditC3
open Finset

/-- The consequence of the 744 medium-degree reference tangents used by graph assembly. -/
def MediumProfileBound (t : ℕ → ℕ → ℚ) : Prop :=
  ∀ (d l : ℕ) (es : List ℕ), 9 ≤ d → d ≤ 39 → l < d → es.length = d-l →
    (∀ e ∈ es, 2 ≤ e) →
      groupValue d l es < sharp*(l+1)+((es.map (degreePotential t d)).sum:ℝ)

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem localProfileBound (t : ℕ → ℕ → ℚ) (low : LowProfileCertificate t)
    (medium : MediumProfileBound t) (v : V) (hv : v ∈ coreVertices G) :
    let eta := fun d e => (degreePotential t d e : ℝ)
    groupMass G (chosenProbability G) v ≤ localBudget G sharp eta v ∧
      (groupMass G (chosenProbability G) v = localBudget G sharp eta v →
        G.degree v = 5 ∧ (leafNeighbors G v).card = 3) := by
  classical
  dsimp only
  let d := G.degree v
  let l := (leafNeighbors G v).card
  let es := neighborDegrees G v
  have hd : 2 ≤ d := (mem_coreVertices G).mp hv
  have hsum := card_coreNeighbors_add_leafNeighbors G v
  have hlen : es.length = d-l := by simp [es,neighborDegrees,d,l]; omega
  have he : ∀ e ∈ es, 2 ≤ e := by
    intro e he
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    exact ((mem_coreNeighbors G).mp (Finset.mem_toList.mp hw)).2
  have hbudget : localBudget G sharp (fun d e => (degreePotential t d e : ℝ)) v =
      sharp*(l+1)+((es.map (degreePotential t d)).sum:ℝ) := by
    simp [localBudget,groupSize,edgeCharge,d,l,es,neighborDegrees,
      List.map_map,Finset.sum_map_toList,Function.comp_def]
  rw [hbudget]
  by_cases h0 : coreNeighbors G v = ∅
  · have h : groupMass G (chosenProbability G) v < sharp*(l+1)+((es.map (degreePotential t d)).sum:ℝ) := by
      simpa [es,neighborDegrees,h0,l] using star_group_strict G hv h0
    exact ⟨h.le, fun hh => (h.ne hh).elim⟩
  have hl : l < d := by
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
    dsimp [d,l]; omega
  have hg := actualGroup_le_groupValue G v
  by_cases hsmall : d ≤ 8
  · obtain ⟨h,ht⟩ := lowDegree_groupValue_le t low hd hsmall hl hlen he
    refine ⟨hg.trans h, fun hh => ?_⟩
    obtain ⟨h1,h2,_⟩ := ht (le_antisymm h (hh ▸ hg))
    exact ⟨h1,h2⟩
  have hs : groupValue d l es < sharp*(l+1)+((es.map (degreePotential t d)).sum:ℝ) := by
    by_cases hh : 40 ≤ d
    · exact highDegree_groupValue_lt t hh hlen
    · exact medium d l es (by omega) (by omega) hl hlen he
  exact ⟨(hg.trans_lt hs).le, fun hh => ((hg.trans_lt hs).ne hh).elim⟩

#print axioms localProfileBound
end KiwiLean.AuditC3
