module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBoxNoTag
public import KiwiLean.SpeyerP2bcSupport.P2bMixedTagEuler

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem rawMixedDemand_euler_zero (M : Matroid (Fin (n+1))) (w₁ w₂ l u : Fin (n+1)→ℝ)
    (hnl : M.IsNonloop 0)
    (hu₁ : ∀ i : Fin n,u i.succ+w₁ i.succ ≤ u 0+w₁ 0)
    (hu₂ : ∀ i : Fin n,u i.succ+w₂ i.succ ≤ u 0+w₂ 0)
    (F G : Finset (Bool×Fin (n+1))) (h₁ : (true,0)∈G) (h₂ : (false,0)∈G) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    ∑ i : I,(if F⊆rawChartTag M w₁ w₂ l u i ∧ Disjoint G (rawChartTag M w₁ w₂ l u i)
       then (1:ℚ) else 0)*rawChartWeight w₁ w₂ l u i = 0 := by
  intro I inst
  let : Fintype I := inst
  let T (s : I) := rawChartTag M w₁ w₂ l u s
  let P (s : I) := rawProfileChart w₁ w₂ l u s
  change (∑ i : I,(if F⊆T i ∧ Disjoint G (T i) then (1:ℚ) else 0)*(-1:ℚ)^(P i).dim)=_
  have hN (i : I) : (P i).carrier.Nonempty := by
    change (boundedProfileChart _ _ _ _ i).carrier.Nonempty
    rw [boundedProfileChart_exact]
    exact i.property.1
  apply left_closed_fibers_euler_zero P hN _ (raw_noTag_fiber M w₁ w₂ l u hnl hu₁ hu₂ F G h₁ h₂)
  intro x
  by_cases hx : x∈rawBox l u
  · have H := (boundedProfileChart_partition rawWall (rawWallValue w₁ w₂ l u)
      (rawBox l u) (rawBox_bounded l u) (rawBox_is_profile_union w₁ w₂ l u) x).mp hx
    obtain ⟨i,hi,hu⟩ := H
    change x∈(P i).carrier at hi
    have E : (F⊆T i ∧ Disjoint G (T i)) ↔ x∈rawMixedDemand M w₁ w₂ l u F G := by
      have hpr : x∈arrangementRegion rawWall (rawWallValue w₁ w₂ l u) i.val :=
        (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u) (rawBox l u) (rawBox_bounded l u) i) ▸ hi
      have hT (a : Bool×Fin (n+1)) : a∈T i ↔ a.2∈tropicalLabel M (if a.1 then w₁ else w₂) x :=
        rawChartTag_exact M w₁ w₂ l u i hpr a
      simp only [Finset.subset_iff,Finset.disjoint_left,rawMixedDemand,rawDemand,mem_ofPred_eq,hx,true_and,hT]
    rw [Finset.sum_eq_single (s:=(Finset.univ : Finset I)) i]
    · simp [indicator,hi,E]
    · intro j _ hj
      have hn : x∉(P j).carrier := fun h=>hj (hu j h)
      simp [indicator,hn]
    · simp
  · have H (i : I) : x∉(P i).carrier := by
      intro hi
      have hpr : x∈arrangementRegion rawWall (rawWallValue w₁ w₂ l u) i.val :=
        (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u) (rawBox l u) (rawBox_bounded l u) i) ▸ hi
      exact hx (i.property.2 hpr)
    have hS : x∉rawMixedDemand M w₁ w₂ l u F G := fun h=>hx h.1.1
    simp [indicator,H,hS]

#print axioms rawMixedDemand_euler_zero
end KiwiLean.Speyer.Structure.Cells
