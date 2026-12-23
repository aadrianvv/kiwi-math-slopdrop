import KiwiLean.S0012.Branching
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A nontrivial nonnegative smoothing fixed point cannot vanish on a
leafless supercritical GW tree. Uses only one sibling and independence:
the zero event at the root and at the first child have equal mass, but a
second nonzero child rules out any positive probability of an atom at zero. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem no_zero_atom (hν : ∀ᵐ k ∂ν, 1 ≤ k) (hbranch : ν (Set.Ici 2) ≠ 0)
    {Z : Set Tree} (hZ : MeasurableSet Z) (hZc : gw ν Zᶜ ≠ 0)
    (hprop : ∀ᵐ T ∂gw ν, T∈Z → ∀ i<T [], below T [i] ∈ Z) : gw ν Z=0 := by
  let C := (fun T => below T [0]) ⁻¹' Z
  let G := (fun T : Tree => T []) ⁻¹' Set.Ici 2
  let f := fun i : ℕ => if i=0 then Z else Zᶜ
  let B : Set (ℕ → Tree) := Set.pi ({0,1} : Finset ℕ) f
  have hB : MeasurableSet B := MeasurableSet.pi (Finset.countable_toSet _) (fun i _ => by by_cases h : i=0 <;> simp [f,h,hZ,hZ.compl])
  have he : gw ν C=gw ν Z := (below_preserving ν [0]).measure_preimage hZ.nullMeasurableSet
  have hC : Z ≤ᵐ[gw ν] C := by
    filter_upwards [hprop,(root_preserving ν).quasiMeasurePreserving.tendsto_ae hν] with T ht hL h
    exact ht h 0 hL
  have hEq : Z =ᵐ[gw ν] C := ae_eq_of_ae_subset_of_measure_ge hC he.le hZ.nullMeasurableSet (measure_ne_top _ _)
  have hBad : gw ν (G ∩ forest [] ⁻¹' B)=0 := by
    have hh : ∀ᵐ T ∂gw ν, T∉(G ∩ forest [] ⁻¹' B) := by
      filter_upwards [hprop,hEq] with T hP hE h
      have hb := h.2
      have hz : below T [0] ∈ Z := by simpa [f,forest] using hb 0 (by simp)
      have hn : below T [1] ∉ Z := by simpa [f,forest] using hb 1 (by simp)
      have ht : T ∈ Z := Eq.mpr hE hz
      exact hn (hP ht 1 h.1)
    simpa only [not_not,ofPred_mem_eq] using ae_iff.mp hh
  have hmG : MeasurableSet[coords (strictDesc [])ᶜ] G := root_coord_outside [] (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2:ℕ)))
  rw [fresh_forest ν [] hmG hB,(root_preserving ν).measure_preimage (s := Set.Ici 2) (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (2:ℕ))).nullMeasurableSet] at hBad
  have hb : Measure.infinitePi (fun _ : ℕ => gw ν) B = (gw ν Z) * (gw ν Zᶜ) := by
    unfold B; rw [Measure.infinitePi_pi _ (fun i _ => by by_cases h : i=0 <;> simp [f,h,hZ,hZ.compl])]
    simp [f]
  rw [hb] at hBad
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hBad).resolve_left hbranch)).resolve_right hZc

theorem ae_strict_pos_of_smoothing {m : ℝ} (hm : 0 < m) (hν : ∀ᵐ k ∂ν, 1 ≤ k)
    (hbranch : ν (Set.Ici 2) ≠ 0) {W : Tree → ℝ} (hW : Measurable W) (hmean : ∫ T, W T ∂gw ν = 1)
    (hnn : ∀ᵐ T ∂gw ν, 0 ≤ W T)
    (hsm : ∀ᵐ T ∂gw ν, W T = (∑ i ∈ Finset.range (T []), W (below T [i]))/m) :
    ∀ᵐ T ∂gw ν, 0 < W T := by
  let Z := {T : Tree | W T=0}
  have hz : MeasurableSet Z := measurableSet_eq_fun hW measurable_const
  have hzc : gw ν Zᶜ ≠ 0 := by
    intro h
    have hall : W =ᵐ[gw ν] 0 := ae_iff.mpr h
    have H := integral_congr_ae hall
    simp [hmean] at H
  have hnc : ∀ᵐ T ∂gw ν, ∀ i, 0 ≤ W (below T [i]) := ae_all_iff.mpr
    (fun i => (below_preserving ν [i]).quasiMeasurePreserving.tendsto_ae hnn)
  have hzero := no_zero_atom ν hν hbranch hz hzc (by
    filter_upwards [hsm,hnc] with T hs hn ht i hi
    change W T=0 at ht
    have hs0 : ∑ j ∈ Finset.range (T []), W (below T [j])=0 :=
      (div_eq_zero_iff.mp (hs.symm.trans ht)).resolve_right hm.ne'
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp hs0 i (Finset.mem_range.mpr hi))
  have hne : ∀ᵐ T ∂gw ν, W T ≠ 0 := ae_iff.mpr (by simpa [Z] using hzero)
  filter_upwards [hnn,hne] with T ha hb
  exact lt_of_le_of_ne ha (Ne.symm hb)

#print axioms ae_strict_pos_of_smoothing
end
end KiwiLean.S0012
