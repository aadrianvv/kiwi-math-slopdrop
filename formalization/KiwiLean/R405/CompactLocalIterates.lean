import KiwiLean.R405.CompactEquicontinuousIterates
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Compactness upgrades local uniform-in-iterate coordinate estimates to a
single global equicontinuity modulus. No cone metric is required. -/
namespace KiwiLean.R405
open Set Filter Function
open scoped Topology
variable {X:Type*} [MetricSpace X] [CompactSpace X]

theorem uniform_iterates_of_local {f:X→X}
    (h : ∀ a:X, ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀ n:ℕ,∀ b:X,
      dist a b<δ→dist ((f^[n]) a) ((f^[n]) b)<ε) :
    ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀ n:ℕ,∀ a b:X,
      dist a b<δ→dist ((f^[n]) a) ((f^[n]) b)<ε := by
  intro ε ep
  by_contra! hfalse
  have P (n:ℕ) : ∃ k:ℕ,∃ a b:X,dist a b<(1:ℝ)/(n+1) ∧
      ε≤dist ((f^[k]) a) ((f^[k]) b) := hfalse _ (by positivity)
  choose k a b hab hlarge using P
  obtain ⟨z,φ,strict,lim⟩ := CompactSpace.tendsto_subseq a
  obtain ⟨δ,dp,small⟩ := h z (ε/2) (half_pos ep)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (δ/2) (half_pos dp)
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp ht (δ/2) (half_pos dp)
  let j := max N M
  have hφ : j≤φ j := strict.id_le j
  have A : dist (a (φ j)) z<δ/2 := hN j (le_max_left _ _)
  have B : (1:ℝ)/(φ j+1)<δ/2 := by
    have H := hM (φ j) ((le_max_right N M).trans hφ)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at H
    exact H
  have Az : dist z (a (φ j))<δ := by rw [dist_comm];linarith
  have Bz : dist z (b (φ j))<δ := by
    have H := dist_triangle z (a (φ j)) (b (φ j))
    have A' : dist z (a (φ j))<δ/2 := by rw [dist_comm];exact A
    linarith [hab (φ j)]
  have C := dist_triangle ((f^[k (φ j)]) (a (φ j))) ((f^[k (φ j)]) z)
    ((f^[k (φ j)]) (b (φ j)))
  have SA := small (k (φ j)) _ Az
  have SB := small (k (φ j)) _ Bz
  rw [dist_comm ((f^[k (φ j)]) (a (φ j))) ((f^[k (φ j)]) z)] at C
  linarith [hlarge (φ j)]

/-- A fixed local chart may provide only an asymptotically vanishing bound
for the chordal displacement of every iterate; this suffices for injectivity
of the original surjective transformation. -/
theorem injective_of_local_iterate_displacement {f:X→X} (hs:Surjective f)
    (h : ∀ a:X, ∀ ε:ℝ,0<ε→∃δ:ℝ,0<δ ∧ ∀ n:ℕ,∀ b:X,
      dist a b<δ→dist ((f^[n]) a) ((f^[n]) b)<ε) : Injective f :=
  injective_of_surjective_uniform_iterates hs (uniform_iterates_of_local h)

#print axioms uniform_iterates_of_local
#print axioms injective_of_local_iterate_displacement
end KiwiLean.R405
