import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
/-! Remove an exhausting family of increasingly permissive walls at the rare
event's own scale, even without any independence between adjacent heights.
Finite real outer measures suffice; the bound is uniform across a triangular
array whenever the two factors K and q are uniform. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set MeasureTheory Filter Real
open scoped ENNReal
theorem geometric_height_exhaustion {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    {A:ℕ→Set Ω} {B:Set Ω} (mono:Monotone A) (ex:∀w∈B,∃m,w∈A m)
    {K q:ℝ} (hK:0≤K) (hq:0≤q) (h1:q<1)
    (price:∀m,μ.real ((B∩A (m+1))\A m)≤K*q^m) (k:ℕ):
    μ.real (B\A k) ≤ K*q^k/(1-q) := by
  classical
  let E:=fun j:ℕ=>(B∩A (j+1))\A j
  have sub:B\A k⊆⋃i,E (k+i):=by
    rintro w ⟨wb,wn⟩
    let h:=ex w wb
    let n:=Nat.find h
    have mem:w∈A n:=Nat.find_spec h
    have gt:k<n:=lt_of_not_ge (fun e=>wn (mono e mem))
    have step:(n-1)+1=n:=by omega
    have out:w∉A (n-1):=Nat.find_min h (show n-1<n by omega)
    refine Set.mem_iUnion.mpr ⟨n-1-k,?_⟩
    rw [show k+(n-1-k)=n-1 by omega]
    exact ⟨⟨wb,step.symm ▸ mem⟩,out⟩
  let f:=fun i:ℕ=>K*q^k*q^i
  have pos(i:ℕ):0≤f i:=by dsimp [f];positivity
  have sm:HasSum f ((K*q^k)*(1-q)⁻¹):=(hasSum_geometric_of_lt_one hq h1).mul_left _
  have bound:μ (B\A k)≤ENNReal.ofReal (K*q^k/(1-q)):=calc
    _ ≤ ∑'i:ℕ,μ (E (k+i)):=(measure_mono sub).trans (measure_iUnion_le _)
    _ ≤ ∑'i:ℕ,ENNReal.ofReal (f i):=by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [←ofReal_measureReal (measure_ne_top μ (E (k+i)))]
      exact ENNReal.ofReal_le_ofReal ((price _).trans_eq (by simp [f,pow_add,mul_assoc]))
    _ = ENNReal.ofReal (K*q^k/(1-q)):=by
      rw [←ENNReal.ofReal_tsum_of_nonneg pos sm.summable,sm.tsum_eq,div_eq_mul_inv]
  change (μ (B\A k)).toReal≤_
  simpa only [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hK (pow_nonneg hq _)) (sub_nonneg.mpr h1.le))]
    using ENNReal.toReal_mono (by finiteness) bound

#print axioms geometric_height_exhaustion
end KiwiLean.R007.Gaussian
