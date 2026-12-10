import KiwiLean.Wave50_8Support.Wave50_8RibbonInterface

open scoped Topology
open Filter Real
namespace KiwiLean.Wave50_8

noncomputable def admissibleCuts (k : ℕ) : Finset (Finset (Fin (k+1))) :=
  Finset.univ.filter (fun I => I.Nonempty ∧ I ≠ Finset.univ)

noncomputable def worstRelativeCycleError (k : ℕ) : ℝ :=
  if h : (admissibleCuts k).Nonempty then
    (admissibleCuts k).sup' h (fun I => |relativeCycleError k I|)
  else 0

theorem worstCycleError_nonneg (k : ℕ) : 0 ≤ worstRelativeCycleError k := by
  unfold worstRelativeCycleError
  split_ifs with h
  · obtain ⟨I,hI⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun I => |relativeCycleError k I|) hI)
  · exact le_rfl

theorem worst_cycle_error_from_character_data
    (input : ∀ k (I : Finset (Fin (k+1))), I.Nonempty → I ≠ Finset.univ →
      15 ≤ k+2 → PublishedCharacterInputs k I) :
    (∀ᶠ k : ℕ in atTop,
      1/((k:ℝ)+1) ≤ worstRelativeCycleError k ∧
      worstRelativeCycleError k ≤ 1/((k:ℝ)+2)+10/((k:ℝ)+2)^2 ∧
      (¬ Even (k+2) → worstRelativeCycleError k = 1/((k:ℝ)+1))) ∧
    Tendsto worstRelativeCycleError atTop (𝓝 0) := by
  have H := actual_uniform_cycle_error_of_character_data input
  have HE : ∀ᶠ k : ℕ in atTop,
      1/((k:ℝ)+1) ≤ worstRelativeCycleError k ∧
      worstRelativeCycleError k ≤ 1/((k:ℝ)+2)+10/((k:ℝ)+2)^2 ∧
      (¬ Even (k+2) → worstRelativeCycleError k = 1/((k:ℝ)+1)) := by
    filter_upwards [H,eventually_gt_atTop (0:ℕ)] with k h hk
    have H0 : ({0} : Finset (Fin (k+1))) ∈ admissibleCuts k := by
      have Hneq : ({0} : Finset (Fin (k+1))) ≠ Finset.univ := by
        intro he
        have hh := Finset.ext_iff.mp he (Fin.last k)
        have Hz : Fin.last k ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
          omega
        simp [Hz] at hh
      simp only [admissibleCuts,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨Finset.singleton_nonempty _,Hneq⟩
    rw [worstRelativeCycleError,dite_eq_left ⟨_,H0⟩]
    refine ⟨?_,?_,?_⟩
    · have hh := Finset.le_sup' (fun I => |relativeCycleError k I|) H0
      simpa only [relativeCycleError_first,abs_of_nonneg (by positivity : 0 ≤ 1/((k:ℝ)+1))] using hh
    · apply Finset.sup'_le
      intro I hi
      have HH := (Finset.mem_filter.mp hi).2
      exact h.1 I HH.1 HH.2
    · intro ho
      apply exact_max_of_upper_and_witness _ _ {0} H0 _
      · intro I hi
        have HH := (Finset.mem_filter.mp hi).2
        exact (h.2 ho).1 I HH.1 HH.2
      · exact (h.2 ho).2.2.2
  refine ⟨HE,?_⟩
  have ht : Tendsto (fun k : ℕ => ((k:ℝ)+2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ)))
  have ht' := ht.add ((ht.pow 2).const_mul 10)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, add_zero] at ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun k : ℕ => 1/((k:ℝ)+2)+10/((k:ℝ)+2)^2) atTop (𝓝 0) by
      simpa only [one_div,div_eq_mul_inv,one_mul,inv_pow] using ht')
  · exact .of_forall worstCycleError_nonneg
  · exact HE.mono fun _ hk => hk.2.1

#print axioms worst_cycle_error_from_character_data
end KiwiLean.Wave50_8
