import KiwiLean.S0004.Strictness
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Topology.Order.Basic

/-! Passing a boundary comparison to the strictly better clustered positions.
No fixed root of the averaged profile is needed. It suffices that its upper
level sets are convex (so log concavity, including zero cases, is enough). -/
namespace KiwiLean.S0004
open Set Filter Polynomial
open scoped Polynomial Topology

lemma even_quasiconcave_bounds {v : ℝ → ℝ} (hv : QuasiconcaveOn ℝ (Icc (-1) 1) v)
    (he : ∀ t ∈ Icc (-1:ℝ) 1, v (-t)=v t) {s : ℝ} (hs : s∈Icc (-1:ℝ) 1) :
    v 1 ≤ v s ∧ v s ≤ v 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hm1 : (-1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have hns : -s∈Icc (-1:ℝ) 1 := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  constructor
  · have H := (hv (v 1)) (x:=-1) ⟨hm1,(he 1 h1).ge⟩ (y:=1) ⟨h1,le_rfl⟩
      (a:=(1-s)/2) (b:=(1+s)/2) (by linarith [hs.2]) (by linarith [hs.1]) (by ring)
    have heq : ((1-s)/2) • (-1:ℝ) + ((1+s)/2) • (1:ℝ) = s := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2
  · have H := (hv (v s)) (x:=s) ⟨hs,le_rfl⟩ (y:=-s) ⟨hns,(he s hs).ge⟩
      (a:=(1/2:ℝ)) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (1/2:ℝ) • s+(1/2:ℝ) • (-s) = 0 := by simp only [smul_eq_mul]; ring
    exact heq ▸ H.2

/-- The nonconstant limit polynomial forces eventual *strict* improvement for
the actual approximants. Only pointwise convergence, symmetry and quasiconcavity
are assumed; no uniformity, root positivity, or log-limit division is used. -/
theorem eventually_strict_comparison_of_cluster {α : Type*} {l : Filter α} [l.NeBot]
    (v : α → ℝ → ℝ) (P : ℝ[X]) (hnc : 0 < P.natDegree)
    (hv : ∀ᶠ a in l, QuasiconcaveOn ℝ (Icc (-1) 1) (v a))
    (he : ∀ᶠ a in l, ∀ t∈Icc (-1:ℝ) 1, v a (-t)=v a t)
    (hlim : ∀ t∈Icc (-1:ℝ) 1, Tendsto (fun a => v a t) l (𝓝 (P.eval t))) :
    ∀ᶠ a in l, v a 1 < v a 0 := by
  have h1 : (1:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have h0 : (0:ℝ)∈Icc (-1:ℝ) 1 := by constructor <;> norm_num
  have bounds (t : ℝ) (ht : t∈Icc (-1:ℝ) 1) : P.eval 1 ≤ P.eval t ∧ P.eval t ≤ P.eval 0 := by
    have H : ∀ᶠ a in l, v a 1 ≤ v a t ∧ v a t ≤ v a 0 := by
      filter_upwards [hv,he] with a ha He using even_quasiconcave_bounds ha He ht
    exact ⟨le_of_tendsto_of_tendsto (hlim 1 h1) (hlim t ht) (H.mono fun _ h => h.1),
      le_of_tendsto_of_tendsto (hlim t ht) (hlim 0 h0) (H.mono fun _ h => h.2)⟩
  have hs : P.eval 1 < P.eval 0 := by
    apply lt_of_le_of_ne (bounds 1 h1).2
    intro H
    have hconst : P = C (P.eval 0) := by
      apply eq_of_infinite_eval_eq
      refine (Icc_infinite (show (-1:ℝ)<1 by norm_num)).mono ?_
      intro t ht
      have B := bounds t ht
      simpa using le_antisymm B.2 (H ▸ B.1)
    rw [hconst,natDegree_C] at hnc
    exact Nat.lt_irrefl _ hnc
  exact (hlim 1 h1).eventually_lt (hlim 0 h0) hs

#print axioms eventually_strict_comparison_of_cluster

end KiwiLean.S0004
