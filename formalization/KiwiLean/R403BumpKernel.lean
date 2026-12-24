import KiwiLean.R403OrbitCompression

/-!
# R403: a continuous physical kernel from disjoint rows

For a fixed physical coordinate at most one translated bump can be
nonzero. This gives a bounded uniformly continuous kernel with finite
propagation and pointwise (not almost-everywhere) convolution law.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace Real ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403.Transfer

variable {E ι : Type*} {b : ι → E → ℂ}
  {C R : ℝ}

def Rows (b : ι → E → ℂ) : Prop :=
  ∀ i j, i ≠ j → ∀ v, b i v = 0 ∨ b j v = 0

def physical (b : ι → E → ℂ) (z : E × E) := ∑' i, b i z.1 * conj (b i z.2)

namespace Rows

variable (h : Rows b)

include h in
lemma row {i : ι} {v : E} (hv : b i v ≠ 0) (w : E) :
    physical b (v,w) = b i v * conj (b i w) := by
  apply tsum_eq_single i
  intro j hj
  rw [(h j i hj v).resolve_right hv, zero_mul]

lemma no_row {v : E} (hv : ∀ i, b i v = 0) (w : E) :
    physical b (v,w) = 0 := by simp [physical, hv]

lemma symmetry (v w : E) :
    physical b (v,w) = conj (physical b (w,v)) := by
  unfold physical
  rw [Complex.conj_tsum]
  simp only [map_mul, starRingEnd_self_apply, mul_comm]

include h in
lemma finite_or_zero (s : Finset ι) (v w : E) :
    (∑ i ∈ s, b i v * conj (b i w)) = physical b (v,w) ∨
    (∑ i ∈ s, b i v * conj (b i w)) = 0 := by
  by_cases hv : ∃ i ∈ s, b i v ≠ 0
  · obtain ⟨i, hi, hvi⟩ := hv
    left
    rw [h.row hvi, Finset.sum_eq_single_of_mem i hi]
    exact fun j _ hj ↦ by rw [(h j i hj v).resolve_right hvi, zero_mul]
  · push Not at hv
    right
    exact Finset.sum_eq_zero fun j hj ↦ by rw [hv j hj, zero_mul]

include h in
lemma partial_limit (v w : E) :
    Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, b i v * conj (b i w)) atTop (𝓝 (physical b (v,w))) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases hv : ∃ i, b i v ≠ 0
  · obtain ⟨i, hi⟩ := hv
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    have hm : i ∈ s := hs (Finset.mem_singleton_self _)
    rw [h.row hi, Finset.sum_eq_single_of_mem i hm]
    exact fun j _ hj ↦ by rw [(h j i hj v).resolve_right hi, zero_mul]
  · push Not at hv
    exact Eventually.of_forall fun s ↦ by simp [hv, no_row hv]


include h in
lemma bound (hb : ∀ i v, ‖b i v‖ ≤ C) (v w : E) :
    ‖physical b (v,w)‖ ≤ C ^ 2 := by
  by_cases hv : ∃ i, b i v ≠ 0
  · obtain ⟨i, hi⟩ := hv
    rw [h.row hi, norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (hb _ _) (hb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hb i v))
  · push Not at hv
    rw [no_row hv, norm_zero]
    exact sq_nonneg _

variable [NormedAddCommGroup E]

include h in
lemma propagation (hz : ∀ i v w, R ≤ dist v w → b i v = 0 ∨ b i w = 0)
    (v w : E) (hd : R ≤ dist v w) : physical b (v,w) = 0 := by
  by_cases hv : ∃ i, b i v ≠ 0
  · obtain ⟨i, hi⟩ := hv
    rw [h.row hi, (hz _ _ _ hd).resolve_left hi, map_zero, mul_zero]
  · push Not at hv
    exact no_row hv w

include h in
lemma uniform (hC : 0 < C) (hb : ∀ i v, ‖b i v‖ ≤ C)
    (hu : ∀ ε > 0, ∃ δ > 0, ∀ i v w, dist v w < δ → dist (b i v) (b i w) < ε) :
    UniformContinuous (physical b) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := hu (ε / 2 / C) (by positivity)
  have hc (v w z : E) (hw : dist w z < δ) :
      dist (physical b (v,w)) (physical b (v,z)) < ε / 2 := by
    by_cases hv : ∃ i, b i v ≠ 0
    · obtain ⟨i, hi⟩ := hv
      rw [h.row hi, h.row hi, dist_eq_norm, ← mul_sub, ← map_sub, norm_mul, Complex.norm_conj]
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _))
      rw [mul_comm, ← lt_div_iff₀ hC, ← dist_eq_norm]
      exact he i w z hw
    · push Not at hv
      rw [no_row hv, no_row hv, dist_self]
      positivity
  refine ⟨δ, hδ, fun ⟨v,w⟩ ⟨u,z⟩ hd ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hd
  apply lt_of_le_of_lt (dist_triangle _ (physical b (v,z)) _)
  have ha := hc v w z hd.2
  have hb' : dist (physical b (v,z)) (physical b (u,z)) < ε / 2 := by
    rw [symmetry v z, symmetry u z, dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
    exact hc z v u hd.1
  exact (add_lt_add ha hb').trans_eq (add_halves ε)

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

include h in
theorem convolution (hu : ∀ i, (∫ v, ‖b i v‖ ^ 2) = 1) (v w : E) :
    (∫ u, physical b (v,u) * physical b (u,w)) = physical b (v,w) := by
  by_cases hv : ∃ i, b i v ≠ 0
  · obtain ⟨i, hi⟩ := hv
    calc
      _ = ∫ u, (↑(‖b i u‖ ^ 2) : ℂ) * physical b (v,w) := by
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only
        rw [h.row hi, h.row hi]
        by_cases hu' : b i u = 0
        · simp [hu']
        rw [h.row hu', Complex.ofReal_pow, ← Complex.conj_mul']
        ring
      _ = _ := by rw [integral_mul_const, integral_complex_ofReal, hu, Complex.ofReal_one, one_mul]
  · push Not at hv
    simp [no_row hv]

#print axioms uniform
#print axioms convolution

end Rows

end KiwiLean.R403.Transfer
