import KiwiLean.P4a.StateDip
import KiwiLean.P4a.WindowDensity
import KiwiLean.P4a.LampertiReadout

/-! Strictly positive killed endpoint kernels in L² for every positive
duration and every countable collection of monitoring times containing
the two endpoints. Includes arbitrarily dense killing grids. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Isonormal
open scoped RealInnerProductSpace
noncomputable section

private def separate {κ : Type} (f : κ ⊕ κ → ℝ) :=
  (f ∘ Sum.inl,f ∘ Sum.inr)

private theorem separate_meas {κ : Type} : Measurable (separate (κ := κ)) :=
  (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inl i : κ ⊕ κ)).prodMk
    (Measurable.of_eval fun i ↦ measurable_pi_apply (Sum.inr i : κ ⊕ κ))

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} [IsProbabilityMeasure P] [Countable ι] {H t : ℝ}

theorem ordinary_killed (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hh : H ≤ 1/2)
    {r : (ℕ → ℝ) → ℝ} (hr : Measurable r)
    (he : ∀ v, ⇑(J (lampertiLoad h₀ h₁ v)) =ᵐ[P]
      r ∘ state (J.comp driveL) (ordinaryState h₀ hh) v)
    (s : ℝ) (ht : 0 < t) (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc 0 t)
    {i j : ι} (hi : q i = 0) (hj : q j = t) :
    let Z := state (J.comp driveL) (ordinaryState h₀ hh)
    let ρ₀ := (noise ℕ).restrict (negative r)
    EquivalentL2 (ρ₀.prod ρ₀)
      ((P.restrict (window Z r q s)).map fun ω ↦ (Z s ω,Z (s+t) ω)) := by
  obtain ⟨b,g,hg,hb₀,hb₁,hv⟩ := ordinary_dip h₀ hh s ht
  let U := fun v i ↦ driveL ((ordinaryState h₀ hh i).load v)
  refine window_density hJ h₀ h₁ (state_meas _ _) hr he s q hq hi hj
    (ordinary_density (branch_law hJ driveL) h₀ hh s ht)
    (Sum.elim (U s) (U (s+t))) separate separate_meas (fun _ ↦ rfl)
    (b := driveL b) ?_ hg ?_
  · rintro (k|k)
    · exact (driveL.inner_map_map _ _).trans (hb₀ k)
    exact (driveL.inner_map_map _ _).trans (hb₁ k)
  intro x hx
  rw [lampertiLoad,dite_eq_left hh]
  exact (driveL.inner_map_map _ _).trans (hv x hx)

theorem paired_killed (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hh : 1/2 < H)
    {r : MixedSpace → ℝ} (hr : Measurable r)
    (he : ∀ v, ⇑(J (lampertiLoad h₀ h₁ v)) =ᵐ[P] r ∘ pairedState J hh h₁ v)
    (s : ℝ) (ht : 0 < t) (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc 0 t)
    {i j : ι} (hi : q i = 0) (hj : q j = t) :
    let Z := pairedState J hh h₁
    let ρ₀ := pairedNoise.restrict (negative r)
    EquivalentL2 (ρ₀.prod ρ₀)
      ((P.restrict (window Z r q s)).map fun ω ↦ (Z s ω,Z (s+t) ω)) := by
  obtain ⟨b,g,hg,hb₀,hb₁,hv⟩ := filtered_dip h₀ h₁ hh s ht
  let U := fun v ↦ Sum.elim (fun i ↦ driveL ((leftModes hh h₁ i).load v))
    (fun j ↦ driveR ((rightModes hh h₁ j).load v))
  have hu (v : ℝ) (hb : ∀ i, ⟪(leftModes hh h₁ i).load v,b⟫ = 0) :
      ∀ i, ⟪U v i,driveL b⟫ = 0 := by
    rintro (k|k)
    · exact (driveL.inner_map_map _ _).trans (hb k)
    rw [real_inner_comm]
    exact drive_orthogonal _ _
  let M := (ℕ ⊕ Unit) ⊕ (ℕ ⊕ Unit)
  let R := fun f : M ⊕ M → ℝ ↦ (separate (separate f).1,separate (separate f).2)
  have hR : Measurable R :=
    (separate_meas.comp separate_meas.fst).prodMk (separate_meas.comp separate_meas.snd)
  refine window_density hJ h₀ h₁ (pairedState_meas _ _ _) hr he s q hq hi hj
    (paired_density hJ hh h₁ s ht) (Sum.elim (U s) (U (s+t))) R hR (fun _ ↦ rfl)
    (b := driveL b) ?_ hg ?_
  · rintro (k|k)
    · exact hu _ hb₀ k
    exact hu _ hb₁ k
  intro x hx
  rw [lampertiLoad,dite_eq_right hh.not_ge]
  change ⟪WithLp.toLp 2 (_,_),WithLp.toLp 2 (b,(0:Driving))⟫ = _
  rw [WithLp.prod_inner_apply,inner_zero_right,add_zero]
  exact hv x hx

#print axioms ordinary_killed
#print axioms paired_killed
end
end KiwiLean.P4a
