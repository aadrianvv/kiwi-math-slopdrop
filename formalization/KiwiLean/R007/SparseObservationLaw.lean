import KiwiLean.R007.SparseStationaryGram
import KiwiLean.P4a.WindowGrid
/-! The monitoring points are literal rational integer times inside the
true grid, not a discretized replacement for the survival event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped NNReal ENNReal RealInnerProductSpace
variable {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} (J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P))

def sparseSample (n:ℕ) (i:Fin n):Lp ℝ 2 P:=J ((hidden 0).load (sparseTime n i))

theorem sparse_sample_law (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (n:ℕ) (i:Fin n):
    HasLaw ⇑(sparseSample J n i) (gaussianReal 0 1) P := by
  let p:=sparseTime n i
  let z:=(hidden 0).load (p:ℝ)
  have h:‖z‖₊^2=(1:ℝ≥0) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_pow,coe_nnnorm,NNReal.coe_one,←real_inner_self_eq_norm_sq]
    rw [show ⟪z,z⟫=covariance ((p:ℝ)-(p:ℝ)) from hidden_position _ _,sub_self]
    norm_num [covariance]
  change HasLaw ⇑(J z) _ P
  simpa only [h] using law z

theorem force_sparse_sample (n:ℕ):∀ᶠ T in atTop,
    ∀i w,w∈window (state J hidden) (fun z=>z (0:Fin 2)) (grid T) 0 → sparseSample J n i w≤0 := by
  filter_upwards [eventually_ge_atTop (8*(n:ℝ)*n)] with T hT
  intro i w hw
  let p:=sparseTime n i
  have pt:(p:ℝ)≤T := by
    apply le_trans _ hT
    dsimp [p,sparseTime];push_cast
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr i.isLt.le) (by positivity)
  have obs:=hw (p:ℚ)
  have g : grid T (p:ℚ) = (p:ℝ) := by simp only [grid,Rat.cast_natCast,max_eq_right (Nat.cast_nonneg p),min_eq_right pt]
  change J ((hidden 0).load (0+grid T (p:ℚ))) w ≤ 0 at obs
  rw [zero_add,g] at obs
  exact obs
#print axioms sparse_sample_law
#print axioms force_sparse_sample
end KiwiLean.R007.Gaussian
