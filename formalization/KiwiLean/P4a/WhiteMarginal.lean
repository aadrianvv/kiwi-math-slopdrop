import KiwiLean.P4a.StateProjection

/-! Marginals of the actual infinite state. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Isonormal
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H a w : ℝ}

theorem ordinary_on (h₀ : 0 < H) (h₁ : H ≤ 1/2) (s : ℝ) :
    Orthonormal ℝ (fun i ↦ (ordinaryState h₀ h₁ i).load s) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  let I : Finset ℕ := {i,j}
  let x : I := ⟨i,by simp [I]⟩
  let y : I := ⟨j,by simp [I]⟩
  have hh := Causal.inner_load (f := ordinaryState h₀ h₁ i) (g := ordinaryState h₀ h₁ j)
    le_rfl s (ordinary_gram h₀ h₁ 0 I x y)
  rw [add_zero,ordinaryProjected_zero,one_apply] at hh
  simpa only [Subtype.ext_iff,x,y] using hh

theorem mixedIndex_inj (I : Finset ℕ) : Function.Injective (mixedIndex I) :=
  Sum.map_injective.mpr ⟨Subtype.val_injective,Function.injective_id⟩

theorem two_indices (i j : ℕ ⊕ Unit) : ∃ (I : Finset ℕ) (x y : ↥I ⊕ Unit),
    mixedIndex I x = i ∧ mixedIndex I y = j := by
  let q := Sum.elim (id : ℕ → ℕ) (fun _ : Unit ↦ 0)
  let I : Finset ℕ := {q i,q j}
  have h (k : ℕ ⊕ Unit) (hk : q k ∈ I) : ∃ z, mixedIndex I z = k := by
    rcases k with k|k
    · exact ⟨.inl ⟨k,hk⟩,rfl⟩
    exact ⟨.inr k,rfl⟩
  obtain ⟨x,hx⟩ := h i (by simp [I])
  obtain ⟨y,hy⟩ := h j (by simp [I])
  exact ⟨I,x,y,hx,hy⟩

theorem mixed_on (h₀ : 1/2 < H) (h₁ : H < 1)
    (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) (s : ℝ) :
    Orthonormal ℝ (fun i ↦ (mixedState h₀ h₁ ha ha' hw i).load s) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  obtain ⟨I,x,y,rfl,rfl⟩ := two_indices i j
  let u := mixedState h₀ h₁ ha ha' hw ∘ mixedIndex I
  have he (k : ↥I ⊕ Unit) : (u k).pulse = white H a w I k := by
    cases k <;> rfl
  have h := white_orthonormal h₀ h₁ ha ha' hw I x y
  rw [← he,← he] at h
  have hh := Causal.inner_load (f := u x) (g := u y) le_rfl s h
  rw [add_zero] at hh
  simp only [(mixedIndex_inj I).eq_iff]
  exact hh

theorem ordinary_marginal (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H ≤ 1/2) (s : ℝ) :
    HasLaw (state J (ordinaryState h₀ h₁) s) (noise ℕ) P :=
  state_law hJ _ _ (ordinary_on h₀ h₁ s)

theorem mixed_marginal (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 1/2 < H) (h₁ : H < 1) (ha : 0 < a) (ha' : a ≤ 1) (hw : 0 < w) (s : ℝ) :
    HasLaw (state J (mixedState h₀ h₁ ha ha' hw) s) (noise (ℕ ⊕ Unit)) P :=
  state_law hJ _ _ (mixed_on h₀ h₁ ha ha' hw s)

#print axioms ordinary_marginal
#print axioms mixed_marginal
end
end KiwiLean.P4a
