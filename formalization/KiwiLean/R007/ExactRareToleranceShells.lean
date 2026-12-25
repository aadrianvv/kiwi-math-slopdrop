import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
/-! Remove the negative entrance-tolerance cutoff UNIFORMLY in the
original changing-size rare measures. Their total masses may diverge:
only polynomial growth of the truncated mass and a summable envelope
for the exact two-size late price on each shell are used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory Filter Set
open scoped ENNReal Topology
theorem true_price_tail_shells {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(stage:Ω→ℕ)
    (F:Ω→ℝ≥0∞)(cost mass:ℕ→ℝ≥0∞)(point:∀x,F x≤cost (stage x))
    (cap:∀j,μ {x|stage x≤j}≤mass j)(R:ℕ):
    (∫⁻x in {x|R≤stage x},F x ∂μ)≤∑'i:ℕ,cost (i+R)*mass (i+R):=by
  let S:=fun i:ℕ=>{x|stage x=i+R}
  have eq:{x|R≤stage x}=⋃i,S i:=by
    ext x;change R≤stage x↔_;simp only[mem_iUnion,S,mem_ofPred_eq]
    constructor
    · intro h;exact ⟨stage x-R,by omega⟩
    · rintro ⟨i,h⟩;omega
  rw [eq];apply (lintegral_iUnion_le S F).trans
  apply ENNReal.tsum_le_tsum;intro i
  calc _≤∫⁻_ in S i,cost (i+R) ∂μ:=by
          apply setLIntegral_mono measurable_const;intro x hx
          exact (point x).trans_eq (congrArg cost hx)
       _=cost (i+R)*μ (S i):=by rw [lintegral_const,Measure.restrict_apply_univ]
       _≤_:=mul_le_mul' le_rfl ((measure_mono (fun _ hx=>(show stage _=i+R from hx).le)).trans (cap (i+R)))

theorem uniform_negative_tail {Ω:ℕ→Type*}[∀n,MeasurableSpace (Ω n)](μ:∀n,Measure (Ω n))
    (stage:∀n,Ω n→ℕ)(F:∀n,Ω n→ℝ≥0∞)(cost mass:ℕ→ℝ≥0∞)
    (point:∀n x,F n x≤cost (stage n x))(cap:∀n j,μ n {x|stage n x≤j}≤mass j)
    (finite:∑'i,cost i*mass i≠∞):
    Tendsto (fun R=>⨆n:ℕ,∫⁻x in {x|R≤stage n x},F n x ∂μ n) atTop (𝓝 0):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add _ finite)
    (fun _=>bot_le) (fun R=>iSup_le (fun n=>true_price_tail_shells (μ n) (stage n) (F n) cost mass (point n) (cap n) R))

theorem summable_polynomial_price (k:ℕ){r:ℝ}(pos:0<r)(C:ℝ):
    ∑'i:ℕ,ENNReal.ofReal (C * ((i:ℝ)^k * Real.exp (-r*i)))≠∞:=
  ((Real.summable_pow_mul_exp_neg_nat_mul k pos).mul_left C).tsum_ofReal_ne_top
#print axioms uniform_negative_tail
end KiwiLean.R007.BlockFourier.MacroBridge
