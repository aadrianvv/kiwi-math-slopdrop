import KiwiLean.R405.CompactEquicontinuousIterates
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compact cone-length comparison. The auxiliary distance is allowed to be
defined via admissible arc infima, so no additional topological metric
instance is needed. Pointwise small radial lengths and a globally positive
ambient length bound are enough, even at the cone points. -/
namespace KiwiLean.R405
open Set Filter Function
open scoped Topology
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem uniform_cone_distance_small (D:X→X→ℝ)
    (sym : ∀ a b,D a b=D b a)
    (tri : ∀ a b c,D a c≤D a b+D b c)
    (local_small : ∀ a:X,∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ ∧ ∀ b:X,dist a b<δ→D a b<ε) :
    ∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ ∧ ∀ a b:X,dist a b<δ→D a b<ε := by
  intro ε ep
  by_contra! h
  have P (n:ℕ) : ∃ a b:X,dist a b<(1:ℝ)/(n+1) ∧ ε≤D a b := by
    exact h _ (by positivity)
  choose a b hab hlarge using P
  obtain ⟨z,φ,strict,lim⟩ := CompactSpace.tendsto_subseq a
  obtain ⟨δ,dp,small⟩ := local_small z (ε/2) (half_pos ep)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (δ/2) (half_pos dp)
  have ht : Tendsto (fun n:ℕ=>(1:ℝ)/(n+1)) atTop (𝓝 0) := by
    have H := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    simpa using H
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp ht (δ/2) (half_pos dp)
  let k := max N M
  have hφ : k≤φ k := strict.id_le k
  have A : dist (a (φ k)) z<δ/2 := hN k (le_max_left _ _)
  have B : (1:ℝ)/(φ k+1)<δ/2 := by
    have H := hM (φ k) ((le_max_right N M).trans hφ)
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at H
    exact H
  have Az : dist z (a (φ k))<δ := by rw [dist_comm];linarith
  have Bz : dist z (b (φ k))<δ := by
    have H := dist_triangle z (a (φ k)) (b (φ k))
    have A' : dist z (a (φ k))<δ/2 := by rw [dist_comm]; exact A
    linarith [hab (φ k)]
  have C := tri (a (φ k)) z (b (φ k))
  rw [sym (a (φ k)) z] at C
  linarith [small _ Az,small _ Bz,hlarge (φ k)]

/-- A nonexpanding transformation for a singular cone length distance is
injective if the original topology is compact and its original separation
is bounded by that distance. This uses only local small radial lengths. -/
theorem cone_nonexpanding_injective {f:X→X} (hs:Surjective f) (D:X→X→ℝ)
    {c:ℝ} (cp:0<c)
    (sym : ∀ a b,D a b=D b a)
    (tri : ∀ a b c,D a c≤D a b+D b c)
    (lower : ∀ a b,c*dist a b≤D a b)
    (local_small : ∀ a:X,∀ ε:ℝ,0<ε→∃ δ:ℝ,0<δ ∧ ∀ b:X,dist a b<δ→D a b<ε)
    (nonexp : ∀ a b,D (f a) (f b)≤D a b) : Injective f := by
  apply injective_of_surjective_uniform_iterates hs
  intro ε ep
  obtain ⟨δ,dp,small⟩ := uniform_cone_distance_small D sym tri local_small _ (mul_pos cp ep)
  refine ⟨δ,dp,fun n a b hab=>?_⟩
  have iter (n:ℕ) : D ((f^[n]) a) ((f^[n]) b)≤D a b := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact (nonexp _ _).trans ih
  exact (mul_lt_mul_iff_right₀ cp).mp ((lower _ _).trans_lt ((iter n).trans_lt (small _ _ hab)))

#print axioms uniform_cone_distance_small
#print axioms cone_nonexpanding_injective
end KiwiLean.R405
