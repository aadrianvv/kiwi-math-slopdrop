import KiwiLean.P4b.LevelTransfer
import KiwiLean.P4b.LampertiRate

/-! No choice of probability space can affect the exponent.
A single rate function applies to every realization of the covariance. -/
namespace KiwiLean.P4b
open Filter MeasureTheory ProbabilityTheory Set Gauss

universe u v
variable {h : ℝ} {θ φ : ℝ → ℝ}

theorem LampertiLaw.same_survival (L : LampertiLaw.{u} h) (M : LampertiLaw.{v} h)
    {T : ℝ} (ht : 0 ≤ T) :
    survival L.samples L.μ T = survival M.samples M.μ T := by
  have he (s : Finset ℝ) : gridProb L.samples L.μ s = gridProb M.samples M.μ s := by
    let t := fun i : ↥s ↦ (i:ℝ)
    have hl := L.grid_law t
    have hm := M.grid_law t
    unfold gridProb samples
    rw [orthant_law (gaussian_grid L.gaussian t).aemeasurable,
      orthant_law (gaussian_grid M.gaussian t).aemeasurable]
    exact le_antisymm (slepian_barrier hl hm (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) _)
      (slepian_barrier hm hl (fun _ ↦ rfl) (fun _ _ ↦ le_rfl) _)
  let := (Set.nonempty_Icc.mpr ht).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq (↥(Icc 0 T))
  exact tendsto_nhds_unique
    ((grid_tendsto (X := L.samples) L.measurable L.paths hz).congr (fun n ↦ he (prefixes z n)))
    (grid_tendsto (X := M.samples) M.measurable M.paths hz)

theorem StationaryRates.at_law (hθ : StationaryRates.{u} θ) (hh : h ∈ Ioo (0:ℝ) 1)
    (L : LampertiLaw.{v} h) : HasRate L.samples L.μ (θ h) := by
  obtain ⟨M,hm⟩ := hθ h hh
  refine ⟨?_,hm.2.congr' ?_⟩
  · filter_upwards [hm.1,eventually_ge_atTop (0:ℝ)] with T ht ht'
    exact (M.same_survival L ht') ▸ ht
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with T ht
    rw [M.same_survival L ht]

theorem StationaryRates.unique (hθ : StationaryRates.{u} θ) (hφ : StationaryRates.{v} φ)
    (hh : h ∈ Ioo (0:ℝ) 1) : θ h = φ h := by
  obtain ⟨L,hl⟩ := hθ h hh
  exact tendsto_nhds_unique hl.2 (hφ.at_law hh L).2

theorem StationaryRates.at_level (hθ : StationaryRates.{u} θ) (hh : h ∈ Ioo (0:ℝ) 1)
    {L : LampertiLaw.{v} h} {I : L.Ω → ℝ → ℝ} {c r : ℝ}
    (hi : L.Rescales I c r) (hc : 0 < c) (hr : 0 < r) :
    HasLevelRate I L.μ (θ h) :=
  hi.level_rate hc hr hh.1 hh.2 (hθ.at_law hh L)

theorem exists_stationary_rates
    (hl : ∀ h ∈ Ioo (0:ℝ) 1, Nonempty (LampertiLaw.{u} h)) :
    ∃ θ : ℝ → ℝ, StationaryRates.{u} θ := by
  classical
  have he (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) :
      ∃ a : ℝ, ∃ L : LampertiLaw.{u} h, HasRate L.samples L.μ a := by
    obtain ⟨L⟩ := hl h hh
    obtain ⟨a,ha⟩ := L.exists_rate hh.1 hh.2
    exact ⟨a,L,ha⟩
  refine ⟨fun h ↦ if hh : h ∈ Ioo (0:ℝ) 1 then (he h hh).choose else 0,?_⟩
  intro h hh
  simpa only [dite_eq_left hh] using (he h hh).choose_spec

#print axioms StationaryRates.at_level
#print axioms StationaryRates.unique
#print axioms exists_stationary_rates
end KiwiLean.P4b
