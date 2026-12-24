import KiwiLean.R404.TriangularReservoirRecords
import KiwiLean.R404.TriangularReservoirAtoms

/-! R404: the conditional hidden marginal is the actual wired interior
law. In the fixed-scale high-frequency branch of FISHER §3–4, the
two adjacent atoms supply every conditional gap, including at π. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular.ReservoirExploration

variable {M : Type*} {r : ℕ} (X : ReservoirExploration r M)

/-- No hidden site is biased by the exterior code. This is the actual
interior marginal, not just an independence statement. -/
theorem conditional_interiorLaw (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) (i : Fin (X.size q.1)) :
    MeasurePreserving (fun ω : Config => (X.layoutOf q).restrictBits ω i)
      (siteLaw p)[|X.record q] ((X.layoutOf q).interiorLaw i p) := by
  have hv : X.Valid q := by
    by_contra hn
    simp [record,hn] at hm
  let ν := fun _ : Site => bernoulliMeasure true false p
  let μe := Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (none : Option (Fin (X.size q.1))) =>
      bernoulliMeasure true false p)
  let μi := fun j : Fin (X.size q.1) => Measure.infinitePi
    (fun _ : maskBlock (X.layoutOf q).interior (some j) => bernoulliMeasure true false p)
  have hmp : MeasurePreserving (infiniteSiteDissection (X.mask q)) (siteLaw p) (μe.prod (Measure.pi μi)) :=
    measurePreserving_infiniteSiteDissection ν (X.mask q)
  have heq : siteLaw p (X.record q) = μe (X.fullExteriorTest q) := by
    rw [X.record_eq_preimage hv,
      ← Measure.map_apply hmp.measurable ((X.measurable_fullExteriorTest q).prod MeasurableSet.univ),
      hmp.map_eq, Measure.prod_prod, measure_univ, mul_one]
  rw [X.record_eq_preimage hv]
  have hsplit := infiniteSite_hidden_product_law ν (X.mask q)
    (X.measurable_fullExteriorTest q) (heq ▸ hm)
  exact (measurePreserving_eval μi i).comp hsplit

theorem conditional_wiredMassLaw (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) (i : Fin (X.count q)) :
    Measure.map (X.hiddenMass q i) (siteLaw p)[|X.record q] =
      (X.layoutOf q).wiredMassLaw (X.activeIndex q i) p := by
  let j := X.activeIndex q i
  have h := X.conditional_interiorLaw p hm j
  change Measure.map ((X.layoutOf q).wiredMass j ∘ fun ω => (X.layoutOf q).restrictBits ω j)
    (siteLaw p)[|X.record q] = (X.layoutOf q).wiredMassLaw j p
  rw [← Measure.map_map ((X.layoutOf q).measurable_wiredMass (X.finite_interior q.1 j)) h.measurable,
    h.map_eq, ReservoirGeometry.wiredMassLaw]

theorem conditional_high_frequency_coupling (p : Set.Icc (0 : ℝ) 1) {q : X.Code}
    (hm : siteLaw p (X.record q) ≠ 0) (i : Fin (X.count q))
    {c : Site} (hc : c ∈ (X.layoutOf q).interior (X.activeIndex q i))
    {N : ℕ} (hN : ((X.layoutOf q).interior (X.activeIndex q i)).ncard ≤ N)
    {ε θ b : ℝ} (hε : 0 ≤ ε) (hp : ε ≤ (p : ℝ)) (hq : ε ≤ 1 - (p : ℝ))
    (hθ : b ≤ |θ|) (hπ : |θ| ≤ Real.pi) :
    PhaseCouplingCertificate (Measure.map (X.hiddenMass q i) (siteLaw p)[|X.record q])
      θ b 1 ((ε ^ N) ^ 2) := by
  rw [X.conditional_wiredMassLaw p hm i]
  exact (X.layoutOf q).wiredMassLaw_phaseCoupling (X.finite_interior q.1 (X.activeIndex q i))
    hc hN p hε hp hq hθ hπ

/-- FISHER §4's high-frequency shell bound before estimating the actual
bad-record probability. Positive-density two-atom certificates in all
bounded-size reservoirs are proved, not passed in. The rate depends
only on the frequency cutoff, bit-probability margin and size bound. -/
theorem uniform_high_frequency_shell_le_bad_add {b ε : ℝ} (hb : 0 < b)
    (hbπ : b ≤ Real.pi) (hε : 0 < ε) (N : ℕ) :
    ∃ κ > 0, ∀ {M : Type*} [Fintype M] {r : ℕ} (X : ReservoirExploration r M)
      (hr : 0 < r) (p : Set.Icc (0 : ℝ) 1)
      (_ : ε ≤ (p : ℝ)) (_ : ε ≤ 1 - (p : ℝ))
      (_ : ∀ m i, ((X.layout m).interior i).Nonempty)
      (_ : ∀ m i, ((X.layout m).interior i).ncard ≤ N)
      {θ : ℝ} (_ : b ≤ |θ|) (_ : |θ| ≤ Real.pi) (B : ℝ),
      ‖shellCharacteristic (shellMass p (r : ℝ)) θ‖ ≤
        (siteLaw p).real ((X.partition hr p).badEvent B) +
          (siteLaw p).real (finiteShell (radialShell clusterRadius (r : ℝ)) clusterVolume) *
            Real.exp (-(κ * B)) := by
  obtain ⟨κ,hκ,hgap⟩ := uniform_measure_phase_gap_of_certificates hb hbπ
    (zero_le_one : (0 : ℝ) ≤ 1) (pow_pos (pow_pos hε N) 2)
  refine ⟨κ,hκ,?_⟩
  intro M _ r X hr p hp hq hNonempty hSize θ hθ hπ B
  have h := (X.partition hr p).shellCharacteristic_le_bad_add
    (radialShell_measurable measurable_clusterRadius _) measurable_clusterVolume θ hκ.le ?_ B
  · rw [ReservoirPartition.badMass_eq_measureReal_badEvent] at h
    exact h
  · intro q hm i
    change ‖∫ ω, latticePhase θ (X.hiddenMass q i ω) ∂(siteLaw p)[|X.record q]‖ ≤ _
    obtain ⟨c,hc⟩ := hNonempty q.1 (X.activeIndex q i)
    have hgap' := hgap (X.conditional_high_frequency_coupling p hm i hc
      (hSize q.1 (X.activeIndex q i)) hε.le hp hq hθ hπ)
    rwa [integral_map (X.measurable_hiddenMass q i).aemeasurable
      (measurable_of_countable (latticePhase θ)).aestronglyMeasurable] at hgap'

#print axioms conditional_interiorLaw
#print axioms conditional_wiredMassLaw
#print axioms uniform_high_frequency_shell_le_bad_add

end KiwiLean.R404.Triangular.ReservoirExploration
