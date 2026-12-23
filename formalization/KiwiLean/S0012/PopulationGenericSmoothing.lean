import KiwiLean.S0012.GaltonWatson
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! Literal convergence and true descendant smoothing from summable
absolute innovations on the normalized finite-generation population. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

/-- Limits commute with a finite collection of child updates, with the
sequence and limit kept opaque to the kernel. -/
theorem finite_average_limit (d : ℕ) (m z : ℝ) (x : ℕ→ℝ) (y : ℕ→ℕ→ℝ) (a : ℕ→ℝ)
    (hx : Tendsto x atTop (𝓝 z)) (hy : ∀ i,Tendsto (y i) atTop (𝓝 (a i)))
    (hr : ∀ n : ℕ,x (n+1)=(∑ i∈Finset.range d,y i n)/m) :
    z=(∑ i∈Finset.range d,a i)/m := by
  have H : Tendsto (fun n : ℕ => ∑ i∈Finset.range d,y i n) atTop
      (𝓝 (∑ i∈Finset.range d,a i)) := tendsto_finsetSum _ (fun i _ => hy i)
  have R : Tendsto (fun n : ℕ => x (n+1)) atTop (𝓝 z) := hx.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique R ((H.div_const m).congr (fun n => (hr n).symm))

theorem ae_smoothing_of_limits (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (P : ℕ→Tree→ℝ) (W : Tree→ℝ)
    (hrec : ∀ n T,P (n+1) T=(∑ i∈Finset.range (T []),P n (below T [i]))/m)
    (hc : ∀ᵐ T ∂gw ν,Tendsto (fun n => P n T) atTop (𝓝 (W T))) :
    ∀ᵐ T ∂gw ν, W T = (∑ i∈Finset.range (T []),W (below T [i]))/m := by
  have allsub : ∀ᵐ T ∂gw ν,∀ i : ℕ,Tendsto (fun n => P n (below T [i])) atTop (𝓝 (W (below T [i]))) :=
    ae_all_iff.mpr fun i => (below_preserving ν [i]).quasiMeasurePreserving.tendsto_ae hc
  filter_upwards [hc,allsub] with T ht hs
  exact finite_average_limit (T []) m (W T) (fun n=>P n T) (fun i n=>P n (below T [i]))
    (fun i=>W (below T [i])) ht hs (fun n=>hrec n T)

#print axioms ae_smoothing_of_limits

end
end KiwiLean.S0012
