import KiwiLean.R404.Dec24ShapeMarkedRecord
import KiwiLean.R404.TriangularReservoirAtoms

/-! R404 / K1613, §2. An event unchanged under resampling hidden sites
has the literal product of the original Bernoulli block laws under
conditioning, even for an infinite exterior. This applies after marking
because the preceding module establishes this visibility for actual
marked membership, not simply for unmarked configurations. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

abbrev externalBits := maskBlock G.interior (none : Option ι) → Bool

def externalCompletion (z : G.externalBits) : Config := fun x =>
  if hx : x ∈ G.exterior then z ⟨x,hx⟩ else false

theorem measurable_externalCompletion : Measurable G.externalCompletion := by
  apply Measurable.of_eval
  intro x
  by_cases hx : x ∈ G.exterior
  · simpa only [externalCompletion,dite_eq_left hx] using
      measurable_pi_apply (⟨x,hx⟩ : maskBlock G.interior (none : Option ι))
  · simpa only [externalCompletion,dite_eq_right hx] using
      (measurable_const (a := false) : Measurable fun _ : G.externalBits => false)

def stableOutside (E : Set Config) : Prop :=
  ∀ ω ∈ E, ∀ ω', Set.EqOn ω ω' G.exterior → ω' ∈ E

theorem stableOutside_preimage {E : Set Config} (h : G.stableOutside E) :
    E = (infiniteSiteDissection (maskEquiv G.interior G.disjoint)) ⁻¹'
      ((G.externalCompletion ⁻¹' E) ×ˢ univ) := by
  ext ω
  let ω' := G.externalCompletion ((infiniteSiteDissection (maskEquiv G.interior G.disjoint) ω).1)
  have he : Set.EqOn ω ω' G.exterior := by
    intro x hx
    dsimp only [ω',externalCompletion,infiniteSiteDissection]
    rw [dite_eq_left hx]
    rfl
  change ω ∈ E ↔ ω' ∈ E ∧ _
  simp only [mem_univ,and_true]
  exact ⟨fun hw => h ω hw ω' he,fun hw => h ω' hw ω (fun _ hx => (he hx).symm)⟩

/-- The joint law, not just unchanged one-block marginals or pairwise
independence. -/
theorem hidden_product_of_stable [Fintype ι] (p : Set.Icc (0:ℝ) 1) {E : Set Config}
    (hE : MeasurableSet E) (hs : G.stableOutside E) (hp : siteLaw p E ≠ 0) :
    MeasurePreserving (fun ω : Config => fun i => G.restrictBits ω i)
      (siteLaw p)[| E] (Measure.pi (fun i => G.interiorLaw i p)) := by
  let e := maskEquiv G.interior G.disjoint
  let T := G.externalCompletion ⁻¹' E
  let μe := Measure.infinitePi fun _ : maskBlock G.interior (none : Option ι) => bernoulliMeasure true false p
  let μh := Measure.pi fun i : ι => Measure.infinitePi (fun _ : maskBlock G.interior (some i) => bernoulliMeasure true false p)
  have hT : MeasurableSet T := hE.preimage G.measurable_externalCompletion
  have heq : E = (infiniteSiteDissection e) ⁻¹' (T ×ˢ univ) := G.stableOutside_preimage hs
  have mp : MeasurePreserving (infiniteSiteDissection e) (siteLaw p)
      (μe.prod μh) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) e
  have hpos : μe T ≠ 0 := by
    have mass : siteLaw p E = μe T := by
      rw [heq, ← Measure.map_apply mp.measurable (hT.prod MeasurableSet.univ),
        mp.map_eq,Measure.prod_prod,measure_univ,mul_one]
    exact mass ▸ hp
  rw [heq]
  exact infiniteSite_hidden_product_law (fun _ : Site => bernoulliMeasure true false p) e hT hpos

#print axioms hidden_product_of_stable
end KiwiLean.R404.Triangular.ReservoirGeometry
