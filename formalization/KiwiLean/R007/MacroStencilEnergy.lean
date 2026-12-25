import KiwiLean.R007.GaussianCurveVariation
import Mathlib.Algebra.Order.Chebyshev
/-! All macro cuts can be tested on a fixed stencil at relative scale:
a single square-integrable energy controls every oscillation. The estimate
counts mesh points only to bound the energy, never union-bounds the tests. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Finset Real KiwiLean.R007.BlockApprox
open scoped ENNReal MeasureTheory ProbabilityTheory

def curveEnergy (f:ℕ→ℝ) (N:ℕ):ℝ:=∑i∈range N,(f (i+1)-f i)^2

theorem finite_stencil_energy (f:ℕ→ℝ){k l N:ℕ}(kl:k≤l)(bound:l≤N):
    (f l-f k)^2≤((l-k:ℕ):ℝ)*curveEnergy f N:=by
  let v:=fun i:ℕ=>f (i+1)-f i
  have E:(∑i∈Finset.Ico k l,v i)=f l-f k:=by
    rw [sum_Ico_eq_sub v kl]
    dsimp only [v];rw [sum_range_sub,sum_range_sub];ring
  have C:=sq_sum_le_card_mul_sum_sq (s:=Finset.Ico k l) (f:=v)
  rw [E,Nat.card_Ico] at C
  apply C.trans;apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi;exact mem_range.mpr ((mem_Ico.mp hi).2.trans_le bound)
  · intro i _ _;exact sq_nonneg _

theorem actual_macro_energy {d:ℕ}(N L:ℕ)(lp:0<L)(δ:ℕ→ℝ){ε:ℝ}
    (ep:0≤ε)(D:∀i∈range d,|δ i|≤ε):
    let Q:=normalCells (fun _=>1) d
    Integrable (fun x=>curveEnergy (thresholdCurve L δ x) N) Q ∧
      (∫x,curveEnergy (thresholdCurve L δ x) N ∂Q)≤
        (N:ℝ)*(((1/(L:ℝ))*ε*sqrt (d:ℝ))^2*normalMoment 2):=by
  intro Q
  let V:=fun (k:ℕ)(x:Fin d→ℝ)=>(thresholdCurve L δ x (k+1)-thresholdCurve L δ x k)^2
  have I(k:ℕ):Integrable (V k) Q ∧ (∫x,V k x ∂Q)≤
      ((1/(L:ℝ))*ε*sqrt (d:ℝ))^2*normalMoment 2:=by
    simpa only [V,sq_abs] using curve_increment_price (d:=d) L k 2 lp δ ep D
  refine ⟨integrable_finsetSum _ (fun k _=>(I k).1),?_⟩
  change (∫x,∑k∈range N,V k x ∂Q)≤_
  rw [integral_finsetSum _ (fun k _=>(I k).1)]
  exact (sum_le_sum (s:=range N) fun k _=>(I k).2).trans_eq (by simp)

theorem normalized_stencil_energy {d N k l:ℕ}(dp:0<d)(kl:k≤l)(bound:l≤N)
    (f:ℕ→ℝ):
    ((f l-f k)/sqrt (d:ℝ))^2≤(((l-k:ℕ):ℝ)/d)*curveEnergy f N:=by
  have dp':0<(d:ℝ):=by exact_mod_cast dp
  rw [div_pow,Real.sq_sqrt dp'.le,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (finite_stencil_energy f kl bound) dp'.le

#print axioms actual_macro_energy
#print axioms normalized_stencil_energy
end KiwiLean.R007.BlockFourier
