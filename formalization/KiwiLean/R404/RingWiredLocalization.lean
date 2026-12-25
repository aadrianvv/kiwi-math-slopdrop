import KiwiLean.R404.RingWiredExterior
/-! # Localizing a pivotal wired crossing without assuming the ambient domain is bounded
If a crossing necessarily sees the repainted core, its entire connected
component stays inside the chosen truncation unless an ORIGINAL-color path
runs from the shoulder to the outside of that truncation. No independence
of the arm, the crossing, or any other observation is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set
def shoulderEscape (O C B : Set Site) : Prop := across O (shore C) Bᶜ
theorem escape_from_wired {U O C B : Set Site} (core : C⊆B) (same : U∩Cᶜ⊆O)
    {c y : Site} (hc : c∈C) (hy : y∉B) (walk : Walk U c y) : shoulderEscape O C B := by
  have far : y∉C := fun h => hy (core h)
  rcases walk.symm.stay_or_first_exit (D:=Cᶜ) far with all|⟨u,v,path,e,_,vc⟩
  · exact (all.target_mem.2 hc).elim
  have sit : u∈shore C := ⟨v,by simpa only [mem_compl_iff,not_not] using vc,e⟩
  exact ⟨u,sit,y,hy,(path.mono same).symm⟩
theorem wired_crossing_truncate {U O C B P T : Set Site} (core : C⊆B) (same : U∩Cᶜ⊆O)
    (must : ¬ across (U∩Cᶜ) P T) (safe : ¬ shoulderEscape O C B) :
    across U P T ↔ across (U∩B) P T := by
  constructor
  · rintro ⟨x,px,y,ty,walk⟩
    rcases walk.avoids_or_visits (D:=C) with stay|⟨c,hc,toCore⟩
    · exact (must ⟨x,px,y,ty,stay⟩).elim
    exact ⟨x,px,y,ty,walk.restrict_of_component fun u toU =>
      of_not_not fun far => safe (escape_from_wired core same hc far (toCore.symm.trans toU))⟩
  rintro ⟨x,hx,y,hy,w⟩
  exact ⟨x,hx,y,hy,w.mono inter_subset_left⟩
theorem double_wired_truncate {U₁ U₂ O₁ O₂ C B P₁ T₁ P₂ T₂ : Set Site}
    (core:C⊆B) (s₁:U₁∩Cᶜ⊆O₁) (s₂:U₂∩Cᶜ⊆O₂)
    (cross₁ : across U₂ P₂ T₂ → ¬across (U₁∩Cᶜ) P₁ T₁)
    (cross₂ : across U₁ P₁ T₁ → ¬across (U₂∩Cᶜ) P₂ T₂)
    (safe₁ : ¬shoulderEscape O₁ C B) (safe₂ : ¬shoulderEscape O₂ C B) :
    (across U₁ P₁ T₁ ∧ across U₂ P₂ T₂) ↔
    (across (U₁∩B) P₁ T₁ ∧ across (U₂∩B) P₂ T₂) := by
  constructor
  · rintro ⟨one,two⟩
    exact ⟨(wired_crossing_truncate core s₁ (cross₁ two) safe₁).mp one,
      (wired_crossing_truncate core s₂ (cross₂ one) safe₂).mp two⟩
  rintro ⟨⟨x,hx,y,hy,w⟩,⟨u,hu,v,hv,q⟩⟩
  exact ⟨⟨x,hx,y,hy,w.mono inter_subset_left⟩,u,hu,v,hv,q.mono inter_subset_left⟩
#print axioms double_wired_truncate
end KiwiLean.R404.Triangular.RimRead
