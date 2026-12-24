module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBoxArrangement
public import KiwiLean.SpeyerP2bcSupport.P2bMixedTagEuler

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

def globalRawDemand (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ) (F : Finset (Bool×Fin n)) : Set (XSpace n) :=
  {p | ∀ x∈F,x.2∈tropicalLabel M (if x.1 then w₁ else w₂) p}

noncomputable def stableDemandIndicator (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ) (F : Finset (Bool×Fin n)) : ℚ :=
  if (globalRawDemand M w₁ w₂ F).Nonempty then 1 else 0

def rawCapturingBox (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ) : Prop :=
  ∀ F, (rawDemand M w₁ w₂ l u F).Nonempty ↔ (globalRawDemand M w₁ w₂ F).Nonempty

theorem rawCapturingBox_mono (M : Matroid (Fin n)) (w₁ w₂ l u l' u' : Fin n→ℝ)
    (h : rawCapturingBox M w₁ w₂ l u) (hl : ∀ i,l' i≤l i) (hu : ∀ i,u i≤u' i) :
    rawCapturingBox M w₁ w₂ l' u' := by
  intro F
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p,hp.2⟩
  · intro hn
    obtain ⟨p,hp⟩ := (h F).mpr hn
    exact ⟨p,⟨fun i=>⟨(hl i).trans (hp.1 i).1,(hp.1 i).2.trans (hu i)⟩,hp.2⟩⟩

theorem raw_capturing_cube_exists (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ) :
    ∃ R : ℝ,0 ≤ R ∧ rawCapturingBox M w₁ w₂ (fun _=>-R) (fun _=>R) := by
  let p (F : Finset (Bool×Fin n)) : XSpace n :=
    if h : (globalRawDemand M w₁ w₂ F).Nonempty then h.choose else 0
  let R : ℝ := ∑ F : Finset (Bool×Fin n), ∑ i : Fin n,|p F i|
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _=>Finset.sum_nonneg fun _ _=>abs_nonneg _
  have bound (F : Finset (Bool×Fin n)) (i : Fin n) : |p F i|≤R :=
    (Finset.single_le_sum (f:=fun i=>|p F i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f:=fun F=>∑ i : Fin n,|p F i|) (fun _ _=>Finset.sum_nonneg (fun _ _=>abs_nonneg _))
        (Finset.mem_univ F))
  refine ⟨R,hR,fun F=>?_⟩
  constructor
  · rintro ⟨q,hq⟩
    exact ⟨q,hq.2⟩
  · intro h
    refine ⟨p F,⟨fun i=>abs_le.mp (bound F i),?_⟩⟩
    dsimp [p]
    rw [dite_eq_left h]
    exact h.choose_spec

noncomputable def stableMixedEuler (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (F G : Finset (Bool×Fin n)) : ℚ :=
  ∑ H∈G.powerset,(-1:ℚ)^H.card*stableDemandIndicator M w₁ w₂ (F∪H)

theorem stableMixedEuler_from_box (M : Matroid (Fin n)) (w₁ w₂ l u : Fin n→ℝ)
    (h : rawCapturingBox M w₁ w₂ l u) (F G : Finset (Bool×Fin n)) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    ∑ i : I,(if F⊆rawChartTag M w₁ w₂ l u i ∧ Disjoint G (rawChartTag M w₁ w₂ l u i)
       then (1:ℚ) else 0)*rawChartWeight w₁ w₂ l u i = stableMixedEuler M w₁ w₂ F G := by
  intro I inst
  let : Fintype I := inst
  change _=∑ H∈G.powerset,(-1:ℚ)^H.card*stableDemandIndicator M w₁ w₂ (F∪H)
  have E := @mixed_tag_euler_inclusion_exclusion I _ inst _ (rawChartTag M w₁ w₂ l u)
    (rawChartWeight w₁ w₂ l u) F G
  refine E.trans ?_
  apply Finset.sum_congr rfl
  intro J _
  congr 1
  have hh := h (F∪J)
  simpa only [stableDemandIndicator,hh] using rawDemand_euler_exact M w₁ w₂ l u (F∪J)

end KiwiLean.Speyer.Structure.Cells
