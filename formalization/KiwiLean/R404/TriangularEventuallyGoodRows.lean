import KiwiLean.R404.TriangularPositiveRowsAssembly
import KiwiLean.R404.TriangularOrdinaryRecordRow

/-! No small reservoir counts are required. Obtain row nonemptiness
only after passing a genuine good-record threshold, then select a
single sufficiently large count uniformly for all physical scales. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular

def EventualOrdinaryRecords {x A B a D : ℝ} (δ : ℝ≥0∞) (k : ℕ) : Prop :=
  ∃ (s c : ℝ), 0 < s ∧ 0 < c ∧
    ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/s⌋₊
      let p := nearCriticalProbability x R
      let n := ⌊R^volumeExponent⌋₊
      ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
        I.Nonempty ∧ c*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
        ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
          ∃ (ξ : ReservoirRecordRow k A B a (min a 1) δ (recordDecay a D))
            (e : Fin (k+1) ≃ Fin (Q.count i)),
            ξ.scale = (l:ℝ)^volumeExponent ∧ ξ.target = n ∧ ξ.exterior = Q.exteriorMass i ∧
            ∀ j, ξ.law j = Q.marginal i (e j)

theorem positive_records_from_eventual_ordinary {x A B a D : ℝ} {δ : ℝ≥0∞}
    (hB : 0 ≤ B) (ha : 0 < a) (hδ : δ ≠ 0)
    (H : ∀ᶠ k : ℕ in atTop, EventualOrdinaryRecords (x := x) (A := A) (B := B) (a := a) (D := D) δ k) :
    ∃ (s c b : ℝ), 0 < s ∧ 0 < c ∧ 0 < b ∧
      ∀ᶠ R : ℝ in atTop,
        let l := ⌊R/s⌋₊
        let p := nearCriticalProbability x R
        let n := ⌊R^volumeExponent⌋₊
        ∃ (ι : Type) (S : Set Config) (Q : ReservoirPartition (siteLaw p) S clusterVolume ι) (I : Finset ι),
          c*(l:ℝ)^(-armExponent) ≤ ∑ i ∈ I, (siteLaw p).real (Q.record i) ∧
          ∀ i ∈ I, siteLaw p (Q.record i) ≠ 0 ∧ Q.exteriorMass i ≤ n ∧
            b/(l:ℝ)^volumeExponent ≤ reservoirProductMass (Q.marginal i) (n-Q.exteriorMass i) := by
  obtain ⟨k₀,h₀⟩ := eventually_atTop.1 H
  let m (j : ℕ) := k₀+j
  have hm : Tendsto m atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    filter_upwards [eventually_ge_atTop N] with j hj
    exact hj.trans (Nat.le_add_left _ _)
  have Hrow j := h₀ (m j) (Nat.le_add_right _ _)
  choose s c hs hc hRec using Hrow
  let X (j : ℕ) := ReservoirRecordRow (m j) A B a (min a 1) δ (recordDecay a D)
  have instX (j : ℕ) : Nonempty (X j) := by
    obtain ⟨R,hR⟩ := (hRec j).exists
    obtain ⟨ι,S,Q,I,⟨i,hi⟩,_hMass,hEach⟩ := hR
    obtain ⟨_hpos,_hn,ξ,_⟩ := hEach i hi
    exact ⟨ξ⟩
  apply positive_record_atoms_of_ordinary_rows_count m hm (X := X) (fun _ z => z)
    (integrable_recordDecay ha D) ha (lt_min ha zero_lt_one) (min_le_right _ _) hB hδ s c hs hc
  intro j
  filter_upwards [hRec j] with R hR
  obtain ⟨ι,S,Q,I,_hI,hMass,hEach⟩ := hR
  exact ⟨ι,S,Q,I,hMass,hEach⟩

#print axioms positive_records_from_eventual_ordinary
end KiwiLean.R404.Triangular
