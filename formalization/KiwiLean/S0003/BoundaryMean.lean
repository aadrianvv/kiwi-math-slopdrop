import KiwiLean.S0003.FiniteAnchor

/-! Averaging the boundary correction over random hyperplane samples. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    [SecondCountableTopology Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {d : ℕ} (F : Θ → Form d)

variable {ι κ : Type*} [LinearOrder ι] [Fintype κ]
    (u : Finset ι) (z : ι → Coord d) {Q : Set (Coord d)}
    {B : κ → Set (Coord d)} {Z : Finset (Coord d)}
    (c : ∀ x, Continuous (fun t => F t x))
    (h : ∀ i ∈ u, z i ∈ Q)
    (r : ∀ i ∈ u, ∀ y ∈ Z, z i + y ∈ Q → y ∈ before u z i)
    (w : ∀ C : Set (Coord d), Convex ℝ C → ∀ x ∈ C, x ∈ Q → ∀ y ∈ C, y ∉ Q →
      ∃ j, (B j ∩ C).Nonempty)

include c h r w

omit [CompactSpace Θ] in
lemma mean_boundary {T : ℝ} (p : 0 < T) (n : ℕ) :
    meanCells ν F (z '' (↑u : Set ι)) n T ≤
      (∑ j, meanCells ν F (B j) n T) +
        ∑ i ∈ u, (sampleLaw ν n T).real (sampleGuard F (z i) ∅ Z n) := by
  let inst := offset_prob p
  let P : IsProbabilityMeasure (sampleLaw ν n T) := by unfold sampleLaw;infer_instance
  let M := sampleLaw ν n T
  let A (i : ι) := sampleGuard F (z i) ∅ Z n
  let V (j : κ) := fun y : (Fin n → Θ) × (Fin n → ℝ) => sampleCount F (B j) y
  let G (i : ι) := fun y => flag (y ∈ A i)
  have H (i : ι) : MeasurableSet (A i) := guard_meas F c _ _ _ _
  have K (i : ι) : Integrable (G i) M := integrable_flag (H i) M
  have L (j : κ) : Integrable (V j) M := sample_integrable ν F c p (B j) n
  have I : Integrable (fun y => ∑ j, V j y) M :=
    integrable_finsetSum _ (fun j _ => L j)
  have J : Integrable (fun y => ∑ i ∈ u, G i y) M :=
    integrable_finsetSum _ (fun i _ => K i)
  have E := integral_mono (sample_integrable ν F c p (z '' (↑u : Set ι)) n)
    (I.add J) (fun y => sample_boundary _ _ _ u z h r w)
  simp only [Pi.add_apply] at E
  have R (i : ι) : (∫ y, G i y ∂M) = M.real (A i) := integral_flag (H i) M
  rw [integral_add I J, integral_finsetSum _ (fun j _ => L j),
    integral_finsetSum _ (fun i _ => K i)] at E
  simp_rw [R] at E
  exact E

theorem expected_boundary {β T : ℝ} (bp : 0 ≤ β) (p : 0 < T)
    (b : ∀ i ∈ u, ∀ θ, ∀ y ∈ cluster (∅ ∪ Z), |F θ (z i+y)| ≤ T) :
    expectedCells ν F β T (z '' (↑u : Set ι)) ≤
      (∑ j, expectedCells ν F β T (B j)) + u.card * pattern ν F β ∅ Z := by
  have I (W : Set (Coord d)) :
      HasSum (fun n => poisson (β*T) n * meanCells ν F W n T) (expectedCells ν F β T W) :=
    (poisson_bound (by positivity) (mean_bound ν F p W)).hasSum
  have H := hasSum_sum (s := Finset.univ) (fun j _ => I (B j))
  have J := hasSum_sum (s := u) (fun i hi => pattern_law ν F c β p (b i hi))
  rw [Finset.sum_const,nsmul_eq_mul] at J
  apply hasSum_le _ (I _) (H.add J)
  intro n
  simp only [←Finset.mul_sum,←mul_add]
  exact mul_le_mul_of_nonneg_left (mean_boundary ν F u z c h r w p n)
    (poisson_nn (by positivity) n)

end Arrangement
end KiwiLean.S0003
