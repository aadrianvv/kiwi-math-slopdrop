import KiwiLean.R404.Dec24ShapeHiddenProduct
import Mathlib.MeasureTheory.Integral.Pi

/-! R404 / K1613, §2. Exact original-law Fourier factors on a literal
exterior-stable subevent. In particular this lemma does not ask for a
conditional gap of the newly marked event; each factor is computed with
the untouched independent Bernoulli bits of one actual reservoir. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular.ReservoirGeometry
variable {ι : Type*} [Fintype ι] (G : ReservoirGeometry ι)

theorem exact_stable_phase (p : Set.Icc (0:ℝ) 1) {E : Set Config}
    (hE : MeasurableSet E) (hs : G.stableOutside E) (bf : ∀ i, (G.interior i).Finite)
    (b : ℕ) (hV : ∀ ω ∈ E, (clusterVolume ω).toNat =
      b + ∑ i, G.wiredMass i (G.restrictBits ω i)) (θ : ℝ) :
    (∫ ω in E, latticePhase θ (clusterVolume ω).toNat ∂siteLaw p) =
      (siteLaw p).real E • (latticePhase θ b *
        ∏ i, ∫ z, latticePhase θ (G.wiredMass i z) ∂G.interiorLaw i p) := by
  by_cases hp : siteLaw p E = 0
  · rw [Measure.restrict_eq_zero.mpr hp,integral_zero_measure]
    simp [measureReal_def,hp]
  let F (i : ι) (z : G.interior i → Bool) := latticePhase θ (G.wiredMass i z)
  have hm (i : ι) : Measurable (F i) :=
    (measurable_of_countable (latticePhase θ)).comp (G.measurable_wiredMass (bf i))
  have mp := G.hidden_product_of_stable p hE hs hp
  have he : (∫ ω, ∏ i, F i (G.restrictBits ω i) ∂(siteLaw p)[| E]) =
      ∏ i, ∫ z, F i z ∂G.interiorLaw i p := by
    calc
      _ = ∫ z, ∏ i, F i (z i) ∂(Measure.pi (fun i => G.interiorLaw i p)) := by
        rw [← mp.map_eq]
        exact (integral_map mp.measurable.aemeasurable
          ((Finset.measurable_prod Finset.univ fun i _ =>
            (hm i).comp (measurable_pi_apply i)).aestronglyMeasurable)).symm
      _ = _ := integral_fintype_prod_eq_prod F
  calc
    _ = ∫ ω in E, latticePhase θ b * ∏ i, F i (G.restrictBits ω i) ∂siteLaw p := by
      apply setIntegral_congr_fun hE
      intro ω hw
      simp only [hV ω hw,latticePhase_add,latticePhase_sum,F]
    _ = _ := by rw [integral_restrict_eq_weighted_cond,integral_const_mul,he]

#print axioms exact_stable_phase
end KiwiLean.R404.Triangular.ReservoirGeometry
