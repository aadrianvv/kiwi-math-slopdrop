module

public import KiwiLean.SpeyerP2bcSupport.P2bReceiverLiftBases
public import KiwiLean.SpeyerP2bcSupport.P2bInteriorRankStrict
public import KiwiLean.SpeyerP2bcSupport.P2bActiveFaceModel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Classical Topology BigOperators

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem intrinsic_tight_affine_is_constant [FiniteDimensional ℝ V] (S : Set V)
    (L : V →L[ℝ] ℝ) (c : ℝ) {x : V} (hx : x∈intrinsicInterior ℝ S) (hxL : L x=c)
    (h : ∀ y∈S,L y≤c) : ∀ y∈S,L y=c := by
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hzL⟩ := (intrinsic_chamber_cross_of_contact S L c hx hxL
    (subset_affineSpan ℝ _ hy) hn).2
  exact (not_lt_of_ge (h z (intrinsicInterior_subset hz))) hzL

theorem actual_receiver_active_face [FiniteDimensional ℝ V] {J : Type*}
    (P : Set V) (cut : J→HyperCut V) (A : Set J) (hA : A.Nonempty)
    {x : V} (hx : x∈intrinsicInterior ℝ (closedActiveFace P cut A))
    (hP : x∈intrinsicInterior ℝ P) :
    closedActiveFace P cut (activeLabels cut x)=closedActiveFace P cut A ∧
      (strictActiveFace P cut (activeLabels cut x)).Nonempty := by
  obtain ⟨a,ha⟩ := hA
  have xA := (intrinsicInterior_subset hx).2
  refine ⟨?_,⟨x,hP,rfl⟩⟩
  apply Subset.antisymm
  · intro y hy
    exact ⟨hy.1,xA.trans hy.2⟩
  · intro y hy
    refine ⟨hy.1,fun j hj k=>?_⟩
    have le (z : V) (hz : z∈closedActiveFace P cut A) :
        ((cut j).1-(cut a).1) z≤(cut j).2-(cut a).2 := by
      have zz := hz.2 ha j
      simp only [sub_apply]
      linarith
    have eq : ((cut j).1-(cut a).1) x=(cut j).2-(cut a).2 := by
      have H := hj a
      have K := le x (intrinsicInterior_subset hx)
      simp only [sub_apply] at K ⊢
      linarith
    have I := intrinsic_tight_affine_is_constant _ _ _ hx eq le y hy
    have Y := hy.2 ha k
    simp only [sub_apply] at I
    linarith

#print axioms actual_receiver_active_face
end KiwiLean.Speyer.Structure.Penultimate
