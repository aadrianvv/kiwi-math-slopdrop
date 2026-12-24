import KiwiLean.R404.Dec24ShapeGyrationCutoff
import KiwiLean.R404.Dec24ShapePhysicalSupport
import KiwiLean.R404.Dec24ShapeCutoffWeakMap

/-! K1613, §5. A measurable squared-gyration observable on the literal
space of finite empirical measures, with arbitrary weak limits of
probability laws on this space. On mass-one compact support laws it
agrees with the physical pair distance. The only probabilistic input is
vanishing support-radius tails; no unbounded-functional continuity is
assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Set Filter MeasureTheory
open scoped ENNReal Topology

-- The weak topology uses the Borel σ-algebra, as in the GPS marked-state modules.
local instance shapeWeakMeasurable : MeasurableSpace (FiniteMeasure (ℝ×ℝ)) := borel _
local instance shapeWeakBorel : BorelSpace (FiniteMeasure (ℝ×ℝ)) := ⟨rfl⟩

def shapeGyrationClip (k : ℕ) (μ : FiniteMeasure (ℝ×ℝ)) : ℝ :=
  Shape.gyrationCutoff shapePhysicalChart continuous_shapePhysicalChart k (Nat.cast_nonneg k) μ

theorem continuous_shapeGyrationClip (k : ℕ) : Continuous (shapeGyrationClip k) :=
  Shape.continuous_gyrationCutoff shapePhysicalChart continuous_shapePhysicalChart k (Nat.cast_nonneg k)

def shapeGyrationObservable (μ : FiniteMeasure (ℝ×ℝ)) : ℝ :=
  (liminf (fun k : ℕ => ENNReal.ofReal (shapeGyrationClip k μ)) atTop).toReal

theorem measurable_shapeGyrationObservable : Measurable shapeGyrationObservable :=
  ENNReal.measurable_toReal.comp (Measurable.liminf (fun k =>
    (continuous_shapeGyrationClip k).measurable.ennreal_ofReal))

theorem shapeGyrationObservable_nonneg (μ : FiniteMeasure (ℝ×ℝ)) : 0≤shapeGyrationObservable μ :=
  ENNReal.toReal_nonneg

def shapeGood (k : ℕ) : Set (FiniteMeasure (ℝ×ℝ)) :=
  {μ | μ.mass=1 ∧ ∀ᵐ u ∂(μ:Measure (ℝ×ℝ)), ‖shapePhysicalChart u‖≤(k:ℝ)}

theorem shapeGyrationClip_eq_pair {k : ℕ} {μ : FiniteMeasure (ℝ×ℝ)}
    (h : μ∈shapeGood k) :
    shapeGyrationClip k μ=Shape.pairGyrationSq (μ:Measure (ℝ×ℝ)) shapePhysicalChart := by
  let : IsProbabilityMeasure (μ:Measure (ℝ×ℝ)) := ⟨by
    rw [←FiniteMeasure.ennreal_mass,h.1,ENNReal.coe_one]⟩
  exact Shape.gyrationCutoff_eq shapePhysicalChart continuous_shapePhysicalChart k (Nat.cast_nonneg k) μ h.2

theorem shapeGood_mono {k l : ℕ} (h : k≤l) : shapeGood k⊆shapeGood l := by
  rintro μ ⟨hm,hk⟩
  exact ⟨hm,hk.mono fun u hu => hu.trans (by exact_mod_cast h)⟩

theorem shapeGyrationObservable_eq_pair {k : ℕ} {μ : FiniteMeasure (ℝ×ℝ)}
    (h : μ∈shapeGood k) :
    shapeGyrationObservable μ=Shape.pairGyrationSq (μ:Measure (ℝ×ℝ)) shapePhysicalChart := by
  have E : (fun l : ℕ => ENNReal.ofReal (shapeGyrationClip l μ)) =ᶠ[atTop]
      (fun _ => ENNReal.ofReal (Shape.pairGyrationSq (μ:Measure (ℝ×ℝ)) shapePhysicalChart)) :=
    eventually_atTop.mpr ⟨k,fun l hl => congrArg ENNReal.ofReal (shapeGyrationClip_eq_pair (shapeGood_mono hl h))⟩
  rw [shapeGyrationObservable,liminf_congr E,liminf_const,ENNReal.toReal_ofReal]
  unfold Shape.pairGyrationSq
  positivity

theorem shapeGyrationClip_eq_observable {k : ℕ} {μ : FiniteMeasure (ℝ×ℝ)}
    (h : μ∈shapeGood k) : shapeGyrationClip k μ=shapeGyrationObservable μ :=
  (shapeGyrationClip_eq_pair h).trans (shapeGyrationObservable_eq_pair h).symm

theorem shapeGyrationLaw_tendsto {P : ℕ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))}
    {ν : ProbabilityMeasure (FiniteMeasure (ℝ×ℝ))} (weak : Tendsto P atTop (𝓝 ν))
    (tail : ∀ ε>0, ∃ k, (∀ n, (P n:Measure (FiniteMeasure (ℝ×ℝ))).real (shapeGood k)ᶜ≤ε) ∧
      (ν:Measure (FiniteMeasure (ℝ×ℝ))).real (shapeGood k)ᶜ≤ε) :
    Tendsto (fun n => (P n).map shapeGyrationObservable) atTop (𝓝 (ν.map shapeGyrationObservable)) := by
  apply Shape.weak_map_of_continuous_approximants weak measurable_shapeGyrationObservable
    shapeGyrationClip continuous_shapeGyrationClip
  intro ε hε
  obtain ⟨k,hk,hν⟩ := tail ε hε
  have sub : {μ | shapeGyrationObservable μ≠shapeGyrationClip k μ}⊆(shapeGood k)ᶜ := by
    intro μ hμ hgood
    exact hμ (shapeGyrationClip_eq_observable hgood).symm
  exact ⟨k,fun n => (measureReal_mono sub).trans (hk n),(measureReal_mono sub).trans hν⟩

#print axioms shapeGyrationLaw_tendsto
#print axioms shapeGyrationObservable_eq_pair
end KiwiLean.R404.Triangular
end
