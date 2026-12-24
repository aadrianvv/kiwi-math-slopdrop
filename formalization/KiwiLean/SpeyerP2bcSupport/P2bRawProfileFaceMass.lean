module

public import KiwiLean.SpeyerP2bcSupport.P2bRawProfileGeometry
public import KiwiLean.SpeyerP2bcSupport.P2bEulerTags
public import KiwiLean.SpeyerP2bcSupport.P2bClippedDifferenceFace

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem rawProfile_euler_for_region
    (w₁ w₂ l u : Fin n → ℝ) (S : Set (XSpace n))
    (hBox : S ⊆ rawBox l u) (hComp : IsCompact S) (hTrop : TropicalClosed S)
    (J : RawTropicalProfiles w₁ w₂ l u → Prop)
    (hJ : ∀ i p, p ∈ (rawProfileChart w₁ w₂ l u i).carrier → (J i ↔ p ∈ S)) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    (∑ i : I, if J i then rawChartWeight w₁ w₂ l u i else 0) =
      if S.Nonempty then 1 else 0 := by
  intro I inst
  let : Fintype I := inst
  let P (i : I) := rawProfileChart w₁ w₂ l u i
  let tag (i : I) : Finset Unit := if J i then {()} else ∅
  have hN (i : I) : (P i).carrier.Nonempty := by
    change (boundedProfileChart _ _ _ _ i).carrier.Nonempty
    rw [boundedProfileChart_exact]
    exact i.property.1
  have tagCond (i : I) : ({()} : Finset Unit) ⊆ tag i ↔ J i := by
    by_cases H : J i <;> simp [tag,H]
  have E := euler_tag_scores P hN tag ({()} : Finset Unit) S hComp hTrop
  simp only [tagCond] at E
  have Cover (p : XSpace n) :
      ∑ i : I, (if J i then (1:ℚ) else 0)*indicator (P i).carrier p = indicator S p := by
    by_cases hp : p ∈ rawBox l u
    · obtain ⟨i,hi,hu⟩ := (boundedProfileChart_partition rawWall (rawWallValue w₁ w₂ l u)
        (rawBox l u) (rawBox_bounded l u) (rawBox_is_profile_union w₁ w₂ l u) p).mp hp
      change p ∈ (P i).carrier at hi
      rw [Finset.sum_eq_single i]
      · simp [indicator,hi,hJ i p hi]
      · intro j _ hj
        have hn : p ∉ (P j).carrier := fun h => hj (hu j h)
        simp [indicator,hn]
      · simp
    · have hnot (i : I) : p ∉ (P i).carrier := by
        intro hi
        have H : p ∈ arrangementRegion rawWall (rawWallValue w₁ w₂ l u) i.val :=
          (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u) (rawBox l u)
            (rawBox_bounded l u) i) ▸ hi
        exact hp (i.property.2 H)
      have hs : p ∉ S := fun hs => hp (hBox hs)
      simp [indicator,hnot,hs]
  calc
    _ = ∑ i : I, (if J i then (1:ℚ) else 0)*(-1:ℚ)^(P i).dim := by
      exact Finset.sum_congr rfl (fun i _=>by by_cases hi : J i <;> simp [hi,P,rawChartWeight])
    _ = _ := E Cover

theorem rawProfile_comparison_const (w₁ w₂ l u : Fin n → ℝ)
    (s : RawTropicalProfiles w₁ w₂ l u)
    {p q : XSpace n}
    (hp : p ∈ (rawProfileChart w₁ w₂ l u s).carrier)
    (hq : q ∈ (rawProfileChart w₁ w₂ l u s).carrier)
    (k : Bool) (i j : Fin n) :
    let w := if k then w₁ else w₂
    (p j-p i ≤ w i-w j ↔ q j-q i ≤ w i-w j) ∧
    (p j-p i = w i-w j ↔ q j-q i = w i-w j) := by
  intro w
  have P := (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u)
    (rawBox l u) (rawBox_bounded l u) s) ▸ hp
  have Q := (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u)
    (rawBox l u) (rawBox_bounded l u) s) ▸ hq
  have E := congrFun ((arrangementProfile_eq_on _ _ _ P).trans
    (arrangementProfile_eq_on _ _ _ Q).symm) (.inl (k,i,j))
  change signAt (p j-p i-(w i-w j)) = signAt (q j-q i-(w i-w j)) at E
  have pos : 0 < p j-p i-(w i-w j) ↔ 0 < q j-q i-(w i-w j) := by
    rw [← signAt_pos, ← signAt_pos,E]
  have neg : p j-p i-(w i-w j)<0 ↔ q j-q i-(w i-w j)<0 := by
    rw [← signAt_neg, ← signAt_neg,E]
  constructor
  · constructor <;> intro H <;> by_contra hn
    · have h := pos.mpr (by linarith : 0 < q j-q i-(w i-w j))
      linarith
    · have h := pos.mp (by linarith : 0 < p j-p i-(w i-w j))
      linarith
  · constructor <;> intro H
    · have h₁ : ¬ 0 < q j-q i-(w i-w j) := fun h=>by linarith [pos.mpr h]
      have h₂ : ¬ q j-q i-(w i-w j)<0 := fun h=>by linarith [neg.mpr h]
      linarith [le_of_not_gt h₁,le_of_not_gt h₂]
    · have h₁ : ¬ 0 < p j-p i-(w i-w j) := fun h=>by linarith [pos.mp h]
      have h₂ : ¬ p j-p i-(w i-w j)<0 := fun h=>by linarith [neg.mp h]
      linarith [le_of_not_gt h₁,le_of_not_gt h₂]

theorem rawProfile_difference_face_mass {A : Type*} (w₁ w₂ l u : Fin n→ℝ)
    (head tail : A → Fin n) (color : A → Bool) (bounds active : Set A) :
    let offs (a : A) :=
      let w := if color a then w₁ else w₂
      w (tail a) - w (head a)
    let S := clippedDifferenceFace head tail offs bounds active l u
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    (∑ i : I, if i.property.1.choose ∈ S then rawChartWeight w₁ w₂ l u i else 0) =
      if S.Nonempty then 1 else 0 := by
  intro offs S I inst
  let : Fintype I := inst
  refine rawProfile_euler_for_region w₁ w₂ l u S (fun _ h=>h.1)
    (clippedDifferenceFace_compact _ _ _ _ _ _ _)
    (fun p hp q hq a b hab => clippedDifferenceFace_min_closed _ _ _ _ _ _ _ _ _ _ _ hp hq hab) _ ?_
  intro i p hp
  have H := boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u)
    (rawBox l u) (rawBox_bounded l u) i
  have hc : i.property.1.choose ∈ (rawProfileChart w₁ w₂ l u i).carrier := H.symm ▸ i.property.1.choose_spec
  have hpb := i.property.2 (H ▸ hp)
  have hcb := i.property.2 i.property.1.choose_spec
  change ((_ ∈ rawBox l u) ∧ _ ∧ _) ↔ ((_ ∈ rawBox l u) ∧ _ ∧ _)
  simp only [hpb,hcb,true_and]
  exact and_congr
    (forall_congr' fun a=>imp_congr_right (fun _=>
      (rawProfile_comparison_const w₁ w₂ l u i hc hp (color a) (tail a) (head a)).1))
    (forall_congr' fun a=>imp_congr_right (fun _=>
      (rawProfile_comparison_const w₁ w₂ l u i hc hp (color a) (tail a) (head a)).2))

#print axioms rawProfile_euler_for_region
#print axioms rawProfile_difference_face_mass
end KiwiLean.Speyer.Structure.Cells
