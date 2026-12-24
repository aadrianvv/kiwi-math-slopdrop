import KiwiLean.R404.ReservoirRecordRowsCount
import KiwiLean.R404.ReservoirProductReindex
import KiwiLean.R404.Dec24PositiveRecordInputsCore

/-! Feed the actual good exterior records to the uniform lattice
local limit, then choose a single large reservoir count k. No atom
probability on those records is taken as input. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

theorem positive_record_atoms_of_ordinary_rows_count
    {X : ℕ → Type} [∀ k, Nonempty (X k)]
    {A B α β : ℝ} {δ : ℝ≥0∞} {g : ℝ → ℝ}
    (m : ℕ → ℕ) (hCount : Tendsto m atTop atTop)
    (rows : ∀ k, X k → ReservoirRecordRow (m k) A B α β δ g)
    (hg : Integrable g volume) (hα : 0 < α) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hB : 0 ≤ B) (hδ : δ ≠ 0)
    {x : ℝ} (s a : ℕ → ℝ) (hs : ∀ k, 0 < s k) (ha : ∀ k, 0 < a k)
    (records : ∀ k, ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/s k⌋₊
      let p := nearCriticalProbability x R
      let n := ⌊R^volumeExponent⌋₊
      ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
        a k*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
        ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
          ∃ (ξ : X k) (e : Fin (m k+1) ≃ Fin (Q.count i)),
            (rows k ξ).scale = (l:ℝ)^volumeExponent ∧
            (rows k ξ).target = n ∧ (rows k ξ).exterior = Q.exteriorMass i ∧
            ∀ j, (rows k ξ).law j = Q.marginal i (e j)) :
    ∃ (s₀ a₀ c₀ : ℝ), 0 < s₀ ∧ 0 < a₀ ∧ 0 < c₀ ∧
      ∀ᶠ R : ℝ in atTop,
        let l := ⌊R/s₀⌋₊
        let p := nearCriticalProbability x R
        let n := ⌊R^volumeExponent⌋₊
        ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
          a₀*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
          ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
            c₀/(l:ℝ)^volumeExponent ≤ reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i) := by
  let D := (1+δ⁻¹).toReal
  have hD : 0 < D := ENNReal.toReal_pos (by simp)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr hδ⟩)
  obtain ⟨k,hk⟩ := eventually_atTop.1
    (uniform_original_atom_of_record_rows_count m hCount rows hg hα hβ hβ1 hB hδ)
  let d := Real.sqrt ((1+16*D*B)*((m k:ℝ)+1))
  let C := Real.sqrt (2*Real.pi)/(4*Real.pi*d*D^(m k))
  have hd : 0 < d := Real.sqrt_pos.2 (by positivity)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨s k,a k,C,hs k,ha k,hC,?_⟩
  filter_upwards [records k] with R hR
  let l := ⌊R/s k⌋₊
  let p := nearCriticalProbability x R
  let n := ⌊R^volumeExponent⌋₊
  obtain ⟨ι,S,Q,I,hm,hAll⟩ := hR
  refine ⟨ι,S,Q,I,hm,?_⟩
  intro i hi
  obtain ⟨hm0,hme,ξ,e,hL,hn,he,hLaw⟩ := hAll i hi
  have instQ : ∀ j, IsProbabilityMeasure (Q.marginal i j) :=
    Q.isProbabilityMeasure_marginal i hm0
  have h := hk k le_rfl ξ
  dsimp only at h
  have hlaw : (rows k ξ).law = fun j => Q.marginal i (e j) := funext hLaw
  rw [hL,hn,he,hlaw,reservoirProductMass_reindex] at h
  refine ⟨hm0,hme,?_⟩
  convert h using 1; dsimp only [C,d,D]; ring

#print axioms positive_record_atoms_of_ordinary_rows_count
end KiwiLean.R404.Triangular
