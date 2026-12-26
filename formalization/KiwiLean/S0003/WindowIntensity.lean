import KiwiLean.S0003.MeanCells
import KiwiLean.S0003.PoissonSeries

/-! Exact expected vertex density and the lower-rank error in a
finite isotropic or anisotropic Poisson hyperplane sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

def cellDensity (β : ℝ) := (β/2)^d/(d.factorial:ℝ)*detMean ν F

def expectedCells (β T : ℝ) (Q : Set (Coord d)) :=
  blend (β*T) (fun n => meanCells ν F Q n T)

omit [CompactSpace Θ] [SecondCountableTopology Θ] [BorelSpace Θ] [TopologicalSpace Θ]
    [MeasurableSpace Θ] in
lemma cell_count_bound (Q : Set (Coord d)) {n : ℕ} (w : (Fin n → Θ) × (Fin n → ℝ)) :
    |sampleCount F Q w| ≤ 2^n := by
  unfold sampleCount count
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => flag_nonneg _)]
  apply (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)).powerset)
    (fun t _ => flag_le (Q ∩ chamber (fun i => F (w.1 i)) w.2 Finset.univ t).Nonempty)).trans
  simp

omit [CompactSpace Θ] [SecondCountableTopology Θ] [BorelSpace Θ] [TopologicalSpace Θ] in
lemma mean_bound {T : ℝ} (p : 0 < T) (Q : Set (Coord d)) (n : ℕ) :
    |meanCells ν F Q n T| ≤ 2^n := by
  let inst := offset_prob p
  let P : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
  unfold meanCells
  rw [←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := 2^n) (Eventually.of_forall
    fun w => by rw [Real.norm_eq_abs];exact cell_count_bound F Q w)).trans
  rw [probReal_univ,mul_one]

theorem window_intensity (c : ∀ x, Continuous (fun t => F t x))
    {β T : ℝ} (bp : 0 ≤ β) (p : 0 < T) {Q : Set (Coord d)} (h : IsSigmaCompact Q)
    (o : IsOpen Q) (b : Convex ℝ Q) (w : ∀ θ, ∀ x ∈ Q, |F θ x| ≤ T) :
    volume.real Q * cellDensity ν F β ≤ expectedCells ν F β T Q ∧
    expectedCells ν F β T Q ≤ lowerPowers (β*T) d + volume.real Q * cellDensity ν F β := by
  let v := (1/(2*T))^d * volume.real Q * detMean ν F
  have K (n : ℕ) : (n.choose d:ℝ)*v ≤ meanCells ν F Q n T ∧
      meanCells ν F Q n T ≤ initial d n+(n.choose d:ℝ)*v := by
    rw [show (n.choose d:ℝ)*v = (1/(2*T))^d * volume.real Q *
      (n.choose d * detMean ν F) by unfold v;ring]
    exact mean_cells_sandwich ν F c p h o b w n
  have E : (β*T)^d/d.factorial*v = volume.real Q * cellDensity ν F β := by
    unfold v cellDensity
    rw [mul_pow,div_pow,one_pow,mul_pow,div_pow]
    field_simp
  rw [←E]
  exact blend_bounds (by positivity) d v (mean_bound ν F p Q) K

end Arrangement
end KiwiLean.S0003
