module

public import KiwiLean.SpeyerP2bcSupport.P2bTropicalCompact
public import KiwiLean.SpeyerP2bcSupport.P2bEulerTags
public import KiwiLean.SpeyerP2bcSupport.P2bRawProfileGeometry

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem rawLabels_constant_on_profile (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    {p q : XSpace n}
    (h : arrangementProfile rawWall (rawWallValue w₁ w₂ l u) p =
      arrangementProfile rawWall (rawWallValue w₁ w₂ l u) q) (v : Bool) :
    let w := if v then w₁ else w₂
    tropicalLabel M w p=tropicalLabel M w q := by
  intro w
  have Eq (i : Fin n) : higherCoordinates M w p i=higherCoordinates M w q i := by
    ext j
    have E := congrFun h (.inl (v,i,j))
    change signAt (p j-p i-(w i-w j))=signAt (q j-q i-(w i-w j)) at E
    simp only [higherCoordinates,mem_ofPred_eq,and_congr_right_iff]
    intro _
    have E₀ : 0 < p j-p i-(w i-w j) ↔ 0 < q j-q i-(w i-w j) := by rw [←signAt_pos,←signAt_pos,E]
    constructor <;> intro H
    · have hq := E₀.mp (by linarith [H])
      linarith
    · have hp := E₀.mpr (by linarith [H])
      linarith
  ext i
  simp only [tropicalLabel,mem_ofPred_eq,Eq]

def rawDemand (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (F : Finset (Bool×Fin n)) : Set (XSpace n) :=
  {p | p∈rawBox l u ∧ ∀ x∈F, x.2∈tropicalLabel M (if x.1 then w₁ else w₂) p}

theorem rawDemand_compact (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ) (F : Finset (Bool×Fin n)) :
    IsCompact (rawDemand M w₁ w₂ l u F) := by
  let G (x : Bool×Fin n) : Set (XSpace n) :=
    {q | x.2∈tropicalLabel M (if x.1 then w₁ else w₂) q}
  have eq : rawDemand M w₁ w₂ l u F = (univ.pi (fun i=>Icc (l i) (u i))) ∩ (⋂ x∈F,G x) := by
    ext p
    simp only [rawDemand,mem_ofPred_eq,rawBox,mem_inter_iff,mem_univ_pi,mem_iInter,G]
  rw [eq]
  apply (isCompact_univ_pi (fun _=>isCompact_Icc)).inter_right
  exact isClosed_iInter fun x=>isClosed_iInter fun _=>isClosed_tropicalLabel_region M _ _

theorem rawDemand_tropicallyClosed (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (F : Finset (Bool×Fin n)) : TropicalClosed (rawDemand M w₁ w₂ l u F) := by
  intro p hp q hq a b hab
  refine ⟨?_,?_⟩
  · intro j
    have hl := min_le_min (show l j+a≤p j+a by linarith [(hp.1 j).1])
      (show l j+b≤q j+b by linarith [(hq.1 j).1])
    have hu := min_le_min (show p j+a≤u j+a by linarith [(hp.1 j).2])
      (show q j+b≤u j+b by linarith [(hq.1 j).2])
    rw [min_add_add_left,hab,add_zero] at hl hu
    exact ⟨hl,hu⟩
  · intro x hx
    exact tropicalLabel_inter_subset M _ _ _ a b ⟨hp.2 x hx,hq.2 x hx⟩

noncomputable def rawChartTag (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (s : RawTropicalProfiles w₁ w₂ l u) : Finset (Bool×Fin n) :=
  Finset.univ.filter (fun x =>
    x.2∈tropicalLabel M (if x.1 then w₁ else w₂) s.property.1.choose)

theorem rawChartTag_exact (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (s : RawTropicalProfiles w₁ w₂ l u) {p : XSpace n}
    (hp : p∈arrangementRegion rawWall (rawWallValue w₁ w₂ l u) s.val) (x : Bool×Fin n) :
    x∈rawChartTag M w₁ w₂ l u s ↔ x.2∈tropicalLabel M (if x.1 then w₁ else w₂) p := by
  have H := arrangementProfile_eq_on _ _ _ s.property.1.choose_spec
  have J := arrangementProfile_eq_on _ _ _ hp
  have E := rawLabels_constant_on_profile M w₁ w₂ l u (H.trans J.symm) x.1
  simp [rawChartTag,E]

theorem rawDemand_euler_exact (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (F : Finset (Bool×Fin n)) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    ∑ i : I,(if F⊆rawChartTag M w₁ w₂ l u i then (1:ℚ) else 0)*rawChartWeight w₁ w₂ l u i =
      if (rawDemand M w₁ w₂ l u F).Nonempty then 1 else 0 := by
  intro I inst
  let : Fintype I := inst
  let T (s : I) := rawChartTag M w₁ w₂ l u s
  let P (s : I) := rawProfileChart w₁ w₂ l u s
  change (∑ i : I,(if F⊆T i then (1:ℚ) else 0)*(-1:ℚ)^(P i).dim)=_
  have hN (i : I) : (P i).carrier.Nonempty := by
    change (boundedProfileChart _ _ _ _ i).carrier.Nonempty
    rw [boundedProfileChart_exact]
    exact i.property.1
  have K := euler_tag_scores P hN T F _ (rawDemand_compact M w₁ w₂ l u F) (rawDemand_tropicallyClosed M w₁ w₂ l u F)
  apply K
  intro x
  by_cases hx : x∈rawBox l u
  · have H := (boundedProfileChart_partition rawWall (rawWallValue w₁ w₂ l u)
      (rawBox l u) (rawBox_bounded l u) (rawBox_is_profile_union w₁ w₂ l u) x).mp hx
    obtain ⟨i,hi,hu⟩ := H
    change x∈(P i).carrier at hi
    have E : F⊆T i ↔ x∈rawDemand M w₁ w₂ l u F := by
      have hpr : x∈arrangementRegion rawWall (rawWallValue w₁ w₂ l u) i.val :=
        (boundedProfileChart_exact rawWall (rawWallValue w₁ w₂ l u) (rawBox l u) (rawBox_bounded l u) i) ▸ hi
      simp only [Finset.subset_iff,rawDemand,mem_ofPred_eq,hx,true_and]
      exact forall_congr' (fun y=>imp_congr_right (fun _=>rawChartTag_exact M w₁ w₂ l u i hpr y))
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
    have hS : x∉rawDemand M w₁ w₂ l u F := fun h=>hx h.1
    simp [indicator,H,hS]

#print axioms rawDemand_euler_exact
end KiwiLean.Speyer.Structure.Cells
