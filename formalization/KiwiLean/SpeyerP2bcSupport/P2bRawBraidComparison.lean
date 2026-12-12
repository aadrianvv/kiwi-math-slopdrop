module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBraidCenter
public import KiwiLean.SpeyerP2bcSupport.P2bRawProfileFaceMass
public import KiwiLean.SpeyerP2bcSupport.P2bBraidDenomEval

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators

variable {n : ℕ}

def CapturesShiftedFaces (w₁ w₂ l u : Fin (n+1) → ℝ) : Prop :=
  ∀ s t : FinOrder (n+1), ∀ J : Finset (Fin n ⊕ Fin n),
    (PlusShiftedFace s t w₁ w₂ J).Nonempty →
    (PlusShiftedFace s t w₁ w₂ J ∩ Set.pi Set.univ (fun i=>Icc (l i) (u i))).Nonempty

noncomputable def rawCenteredScore
    (w₁ w₂ l u : Fin (n+1) → ℝ) (s : RawTropicalProfiles w₁ w₂ l u) : RealZeroSum n :=
  centerScores (s.property.1.choose+w₁)

noncomputable def rawIntegerChartWeight
    (w₁ w₂ l u : Fin (n+1) → ℝ) (s : RawTropicalProfiles w₁ w₂ l u) : ℤ :=
  (-1:ℤ)^(rawProfileChart w₁ w₂ l u s).dim

theorem rawProfile_pair_euler_mass (w₁ w₂ l u : Fin (n+1) → ℝ)
    (hcap : CapturesShiftedFaces w₁ w₂ l u)
    (s t : FinOrder (n+1)) (J : Finset (Fin n ⊕ Fin n))
    (hne : ∃ z, let d := centerScores (w₁-w₂)
      (refinesPoint s z ∧ refinesPoint t (z-d)) ∧ J ⊆ active (pairRows s t) (pairLevels t d) z) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    let p (i : I) := rawCenteredScore w₁ w₂ l u i
    let d := centerScores (w₁-w₂)
    (∑ i : I, if (refinesPoint s (p i) ∧ refinesPoint t (p i-d)) ∧
        J ⊆ active (pairRows s t) (pairLevels t d) (p i)
      then rawIntegerChartWeight w₁ w₂ l u i else 0) = 1 := by
  intro I inst p d
  let : Fintype I := inst
  let S := PlusShiftedFace s t w₁ w₂ J ∩ Set.pi Set.univ (fun i=>Icc (l i) (u i))
  have hs : S.Nonempty := hcap s t J (shift_face_nonempty_from_normalized s t w₁ w₂ J hne)
  have he := rawProfile_difference_face_mass w₁ w₂ l u (pairEdgeRight s t)
    (pairEdgeLeft s t) pairColor univ (J : Set (Fin n ⊕ Fin n))
  have hS := plusShiftedFace_clipped s t w₁ w₂ l u J
  change (∑ i : I, if i.property.1.choose ∈ _ then rawChartWeight w₁ w₂ l u i else 0) =
    (if (_ : Set (Fin (n+1)→ℝ)).Nonempty then 1 else 0) at he
  rw [← hS,ite_eq_left hs] at he
  have E (i : I) : i.property.1.choose ∈ S ↔
      (refinesPoint s (p i) ∧ refinesPoint t (p i-d)) ∧
        J ⊆ active (pairRows s t) (pairLevels t d) (p i) := by
    have H := i.property.2 i.property.1.choose_spec
    exact ⟨fun h=>h.1,fun h=>⟨h,by simpa only [mem_univ_pi,rawBox,mem_ofPred_eq] using H⟩⟩
  have E' (i : I) : i.property.1.choose ∈
      (PlusShiftedFace s t w₁ w₂ J ∩ Set.pi Set.univ (fun j=>Icc (l j) (u j))) ↔
      (refinesPoint s (p i) ∧ refinesPoint t (p i-d)) ∧
        J ⊆ active (pairRows s t) (pairLevels t d) (p i) := E i
  simp only [E',rawChartWeight] at he
  unfold rawIntegerChartWeight
  exact_mod_cast he

theorem rawProfile_scalar_pair (w₁ w₂ l u : Fin (n+1) → ℝ)
    (hgen : LinearIndependent ℚ (w₂-w₁)) (hcap : CapturesShiftedFaces w₁ w₂ l u)
    (T : Fin (n+1)→ℝˣ) (hT : Function.Injective T) (s t : FinOrder (n+1)) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    let p (i : I) := rawCenteredScore w₁ w₂ l u i
    let d := centerScores (w₁-w₂)
    (∑ i : I, ((rawIntegerChartWeight w₁ w₂ l u i : ℤ) : ℝ) *
      tiedInv s (p i) (fun e=>T e) * tiedInv t (p i-d) (fun e=>T e)) =
      if s=t then 1/ratioPathDenom (List.ofFn (fun e => (T (s e) : ℝ))) else 0 := by
  intro I inst p d
  let : Fintype I := inst
  let compat (i : I) := refinesPoint s (p i) ∧ refinesPoint t (p i-d)
  let X := {i : I // compat i}
  let : Fintype X := Fintype.ofFinite X
  by_cases h : ∃ z, refinesPoint s z ∧ refinesPoint t (z-d)
  · let wp (i : I) := rawIntegerChartWeight w₁ w₂ l u i
    let p' (i : X) := p i
    let w' (i : X) := wp i
    have leaf (q : RealZeroSum n) (_ : refinesPoint s q ∧ refinesPoint t (q-d)) :
        LeafPivot (fun i : active (pairRows s t) (pairLevels t d) q=>(descendingPairArrow s t i).coords) := by
      apply descending_active_leaf_of_rational_shift s t q d q.val (w₂-w₁) hgen
      · intro i j; rfl
      · intro i j
        have E : q-d = centerScores (q.val+(w₂-w₁)) := by
          calc
            _ = centerScores q.val - centerScores (w₁-w₂) :=
              congrArg (fun x : RealZeroSum n=>x-d) (centerScores_normalized q).symm
            _ = _ := by
              rw [←centerScores_sub]
              congr 1
              abel
        rw [E,centerScores_diff]
    have mass (J : Finset (Fin n ⊕ Fin n))
        (hne : ∃ z, (refinesPoint s z ∧ refinesPoint t (z-d)) ∧
          J ⊆ active (pairRows s t) (pairLevels t d) z) :
        (∑ i : X, if J ⊆ active (pairRows s t) (pairLevels t d) (p' i) then w' i else 0) = 1 := by
      have E := rawProfile_pair_euler_mass w₁ w₂ l u hcap s t J hne
      let g (i : I) : ℤ := if J ⊆ active (pairRows s t) (pairLevels t d) (p i) then wp i else 0
      have E₁ : ∑ i ∈ Finset.univ.filter compat, g i = ∑ i : X, g i.val :=
        Finset.sum_subtype _ (fun i=>by simp [compat]) g
      rw [← E₁,Finset.sum_filter]
      change (∑ i : I, if compat i then g i else 0) = 1
      change (∑ i : I, if compat i ∧ J ⊆ active (pairRows s t) (pairLevels t d) (p i)
        then wp i else 0) = 1 at E
      refine Eq.trans ?_ E
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : compat i <;> simp [hi,g]
    have E := boxed_descending_pair_scalar T hT s t d p' w' h (fun i=>i.property) leaf mass
    let g (i : I) : ℝ := (wp i : ℝ) / (tiedRatioDenom s (p i) (fun e=>T e) *
      tiedRatioDenom t (p i-d) (fun e=>T e))
    have conv : (∑ i : I, (wp i:ℝ) * tiedInv s (p i) (fun e=>T e) *
        tiedInv t (p i-d) (fun e=>T e)) = ∑ i ∈ Finset.univ.filter compat,g i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h₁ : refinesPoint s (p i) <;> by_cases h₂ : refinesPoint t (p i-d) <;>
        simp [tiedInv,g,h₁,h₂,div_eq_mul_inv,mul_assoc]
      exact Or.inl (mul_comm _ _)
    have K : ∑ i ∈ Finset.univ.filter compat,g i = ∑ i : X,g i.val :=
      Finset.sum_subtype _ (fun i=>by simp) g
    rw [conv,K]
    exact E
  · have ne : s≠t := by
      intro eq
      subst t
      obtain ⟨x,hx⟩ := descendingPair_diagonal_nonempty s d
      exact h ⟨x,(descendingPair_feasible s s d x).mp hx⟩
    rw [ite_eq_right ne]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h₁ : refinesPoint s (p i)
    · have h₂ : ¬ refinesPoint t (p i-d) := fun h₂ => h ⟨p i,h₁,h₂⟩
      simp [tiedInv,h₂]
    · simp [tiedInv,h₁]

#print axioms rawProfile_pair_euler_mass
#print axioms rawProfile_scalar_pair
end KiwiLean.Speyer.Structure.Cells
