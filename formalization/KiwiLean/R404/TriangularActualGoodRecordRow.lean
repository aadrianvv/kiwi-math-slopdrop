import KiwiLean.R404.TriangularOrdinaryRecordRow
import KiwiLean.R404.TriangularReservoirRecordMarkov
import KiwiLean.R404.TriangularPositiveRecordGlue

/-! Audit (18) against the actual record marginals, and build the exact
§9 row from that score, ordinary tails, and finite-law characteristic
bounds. No independence or lattice atom is assumed anew. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404

namespace ReservoirPartition
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {S : Set Ω} {V : Ω → ℕ∞} (Q : ReservoirPartition μ S V ι)

omit [IsFiniteMeasure μ] in
theorem recordMomentScore_eq_marginals (L : ℝ) (i : ι) {k : ℕ}
    (e : Fin (k+1) ≃ Fin (Q.count i)) :
    Q.recordMomentScore L i =
      (Q.exteriorMass i:ℝ)/L + ∑ j : Fin (k+1), ∫ n : ℕ, ((n:ℝ)/L)^4 ∂Q.marginal i (e j) := by
  unfold recordMomentScore
  congr 1
  refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
  unfold marginal
  rw [integral_map (Q.measurable_hidden i (e j)).aemeasurable
    (measurable_of_countable (fun n : ℕ => ((n:ℝ)/L)^4)).aestronglyMeasurable]

def ordinaryRowOfScore (i : ι) (hpos : μ (Q.record i) ≠ 0) {k : ℕ}
    (e : Fin (k+1) ≃ Fin (Q.count i)) {A B a D L : ℝ} {δ : ℝ≥0∞}
    (hD : 1 ≤ D) (ha : 0 < a) (hL : 0 < L) (hπ : 1 ≤ Real.pi*L) (n : ℕ)
    (hScore : Q.recordMomentScore L i ≤ B*((k:ℝ)+1))
    (hStart : ∀ W : ℕ, (W:ℝ) ≤ B*((k:ℝ)+1)*L →
        W ≤ n ∧ (W:ℝ)+L*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (n:ℝ))
    (hEnd : (n:ℝ) ≤ 2*(A*L)*(k:ℝ))
    (hTail : ∀ j : Fin (k+1), j ≠ 0 → δ ≤ Q.marginal i (e j) {v : ℕ | 4*A*L ≤ (v:ℝ)})
    (hInt : ∀ j : Fin (k+1), Integrable (fun v : ℕ => ((v:ℝ)/L)^4) (Q.marginal i (e j)))
    (hCF : ∀ j : Fin (k+1), ∀ u, |u| ≤ Real.pi*L →
      ‖∫ k₀, latticePhase (u/L) k₀ ∂Q.marginal i (e j)‖ ≤ 1-a*min (u^2) 1 ∧
        ‖∫ k₀, latticePhase (u/L) k₀ ∂Q.marginal i (e j)‖ ≤ Triangular.recordDecay a D u) :
    ReservoirRecordRow k A B a (min a 1) δ (Triangular.recordDecay a D) := by
  let P (j : Fin (k+1)) := Q.marginal i (e j)
  have instP : ∀ j, IsProbabilityMeasure (P j) := fun j => Q.isProbabilityMeasure_marginal i hpos (e j)
  have hS := (Q.recordMomentScore_eq_marginals L i e).symm ▸ hScore
  have hw : (Q.exteriorMass i:ℝ)/L ≤ B*((k:ℝ)+1) := by
    have H : 0 ≤ ∑ j : Fin (k+1), ∫ m : ℕ, ((m:ℝ)/L)^4 ∂P j :=
      Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
    linarith only [hS,H]
  have hB : (∑ j : Fin (k+1), ∫ m : ℕ, ((m:ℝ)/L)^4 ∂P j) ≤ B*((k:ℝ)+1) := by
    have H : 0 ≤ (Q.exteriorMass i:ℝ)/L := by positivity
    linarith only [hS,H]
  obtain ⟨hw₀,hw₁⟩ := hStart (Q.exteriorMass i) ((div_le_iff₀ hL).mp hw)
  exact Triangular.ordinaryRecordRow hD ha hL hπ n (Q.exteriorMass i) hw₀
    P hTail hInt hB hw₁ hEnd hCF

#print axioms recordMomentScore_eq_marginals
#print axioms ordinaryRowOfScore
end ReservoirPartition
end KiwiLean.R404
