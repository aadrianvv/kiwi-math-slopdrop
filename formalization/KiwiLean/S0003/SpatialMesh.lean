import KiwiLean.S0003.AtlasSample

/-! A concrete mesh built from the distances of a labelled point set.
Sites with equal images retain their own labels. Outside the sample
the neighbourhood is a singleton, as required by the global mesh API. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement

namespace Spatial

variable {α M : Type*} [LinearOrder α] [PseudoMetricSpace M]
    (s : Finset α) (z : α → M) (R : ℝ)

def ball (i : α) : Finset α := by
  classical
  exact insert i (if i ∈ s then s.filter (fun j => dist (z i) (z j) ≤ R) else ∅)

lemma ball_mem (i j : α) :
    j ∈ ball s z R i ↔ j = i ∨ i ∈ s ∧ j ∈ s ∧ dist (z i) (z j) ≤ R := by
  by_cases h : i ∈ s <;> simp [ball,h]

def mesh : Mesh α where
  sites := s
  around := ball s z R
  self i := (ball_mem _ _ _ _ _).mpr (Or.inl rfl)
  symm := by
    intro i j h
    rw [ball_mem] at h ⊢
    rcases h with rfl|⟨a,b,c⟩
    · exact Or.inl rfl
    exact Or.inr ⟨b,a,(dist_comm _ _).le.trans c⟩

lemma layer {k : ℕ} {t : Finset α} :
    t ∈ (mesh s z R).layer k ↔ t ⊆ s ∧ t.card = k ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → R < dist (z i) (z j) := by
  rw [Mesh.layer_mem]
  constructor
  · rintro ⟨⟨sub,card⟩,h⟩
    refine ⟨sub,card,fun i hi j hj ne => lt_of_not_ge fun b => h i hi j hj ne ?_⟩
    exact (ball_mem _ _ _ _ _).mpr (Or.inr ⟨sub hi,sub hj,b⟩)
  rintro ⟨sub,card,h⟩
  refine ⟨⟨sub,card⟩,fun i hi j hj ne b => ?_⟩
  rcases (ball_mem _ _ _ _ _).mp b with e|⟨_,_,a⟩
  · exact ne e.symm
  exact (h i hi j hj ne).not_ge a

lemma earlier {i j : α} : j ∈ (mesh s z R).earlier i ↔
    i ∈ s ∧ j ∈ s ∧ j < i ∧ dist (z i) (z j) ≤ R := by
  simp only [Mesh.earlier,Finset.mem_filter,Finset.mem_inter,mesh,ball_mem]
  constructor
  · rintro ⟨⟨e,h⟩,l⟩
    exact ⟨(e.resolve_left l.ne).1,h,l,(e.resolve_left l.ne).2.2⟩
  rintro ⟨h,k,l,a⟩
  exact ⟨⟨Or.inr ⟨h,k,a⟩,k⟩,l⟩

end Spatial
end KiwiLean.S0003
