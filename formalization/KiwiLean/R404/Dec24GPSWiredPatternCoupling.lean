import KiwiLean.R398.WiredComparison

/-! A common replenished one-arm circuit couples *all* the site occupation
bits throughout an interior block simultaneously, even after conditioning
two different outer domains to be reached from the inner disk. There is
no union bound over the block sites and no independence assumption. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

def occupiedPattern (U A : Set Site) (w : Config) (x : A) : Bool := decide (x.val ∈ wired U w)

theorem measurable_occupiedPattern {U : Set Site} (u : U.Finite) (A : Set Site) :
    Measurable (occupiedPattern U A) := by
  apply finite_local_measurable u
  intro w v eq
  funext x
  simp only [occupiedPattern,wired_local eq]

theorem shared_refreshed_pattern {A U V : Set Site} {w v : Config}
    (shared : SharedCircuit A U V w v) (ξ : Config) :
    occupiedPattern U A (refresh A w ξ) = occupiedPattern V A (refresh A v ξ) := by
  obtain ⟨C,inside,wl,wr,same⟩ := shared
  have eq (z : Site) (hz : z ∈ C.inside 0) : refresh A w ξ z = refresh A v ξ z := by
    by_cases h : z ∈ A
    · simp [refresh_in h]
    · rw [refresh_out h,refresh_out h,same z hz h]
  funext x
  have h := (wl.refresh_inside inside ξ).shield.wire_agrees (wr.refresh_inside inside ξ).shield
    eq (inside x.property)
  simp only [occupiedPattern,h]

private theorem probability_gap_outside {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B D : Set Ω} (eq : ∀ t ∉ D, t ∈ A ↔ t ∈ B) :
    |μ.real A - μ.real B| ≤ μ.real D := by
  have ab : A ⊆ B ∪ D := fun x hx => or_iff_not_imp_right.mpr (fun out => (eq x out).mp hx)
  have ba : B ⊆ A ∪ D := fun x hx => or_iff_not_imp_right.mpr (fun out => (eq x out).mpr hx)
  have u := (measureReal_mono (μ := μ) ab).trans (measureReal_union_le _ _)
  have v := (measureReal_mono (μ := μ) ba).trans (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith only [u],by linarith only [v]⟩

/-- All Borel observables of the entire wired-occupation configuration on
the interior have the same total-variation bound as the failure of one
shared circuit, independent of domain, block size, or number of sites. -/
theorem whole_pattern_total_variation {U V : Set Site} {ℓ : ℝ} (pair : CircuitPair U V ℓ)
    (u : Domain U) (v : Domain V) (lp : 1 ≤ ℓ)
    (B : Set (inner ℓ → Bool)) (mb : MeasurableSet B) :
    |(reachLaw U (100*ℓ)).real (occupiedPattern U (inner ℓ) ⁻¹' B) -
      (reachLaw V (100*ℓ)).real (occupiedPattern V (inner ℓ) ⁻¹' B)| ≤ pair.error := by
  have l := refreshed_marginal u lp pair.left
  have r := refreshed_marginal v lp pair.right
  have first : MeasurePreserving Prod.fst (pair.law.prod (siteLaw critical)) pair.law :=
    measurePreserving_fst
  rw [←l.measureReal_preimage (mb.preimage (measurable_occupiedPattern u.1 _)).nullMeasurableSet,
    ←r.measureReal_preimage (mb.preimage (measurable_occupiedPattern v.1 _)).nullMeasurableSet,
    CircuitPair.error,←first.measureReal_preimage pair.measurable.nullMeasurableSet]
  apply probability_gap_outside
  rintro ⟨p,ξ⟩ good
  change p ∉ pair.failure at good
  change occupiedPattern U _ (refresh _ p.1 ξ) ∈ B ↔ occupiedPattern V _ (refresh _ p.2 ξ) ∈ B
  rw [shared_refreshed_pattern (pair.success p good)]

#print axioms whole_pattern_total_variation
end KiwiLean.R404.GPSOccupation
end
