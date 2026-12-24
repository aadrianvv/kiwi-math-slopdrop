import KiwiLean.R404.Dec24ShapeExactSequence
import KiwiLean.R404.Dec24ShapeNaturalTail
/-! Place the ordinary exact-n scaling sequence inside the common-family
entry point of Theorem A. This is the original raw variable z; there
is no square-clock reparametrization or fixed-probability restriction. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
def naturalSequence {z:ℝ} (n:ℕ→ℕ)(p:ℕ→Set.Icc (0:ℝ) 1)
    (npos:∀i,0<n i)(pos:∀i,0<fullVolumeMass (p i) (n i))
    (large:Tendsto n atTop atTop)
    (bias:Tendsto (fun i=>((p i:ℝ)-1/2)*(n i:ℝ)^(36/91:ℝ)) atTop (𝓝 z)):ShapeExactSequence z 1 where
  R i:=shapeNaturalScale (n i)
  p:=p
  n:=n
  positiveR i:=Real.rpow_pos_of_pos (by exact_mod_cast npos i) _
  large:=(tendsto_rpow_atTop (div_pos one_pos volumeExponent_pos)).comp (tendsto_natCast_atTop_atTop.comp large)
  bias:=by
    convert bias using 1
    funext i
    congr 1
    rw [shapeNaturalScale,←Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num [volumeExponent]
  size:=by
    convert (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))) using 1
    funext i
    rw [shapeNaturalScale,←Real.rpow_mul (Nat.cast_nonneg _),one_div,inv_mul_cancel₀ volumeExponent_pos.ne',Real.rpow_one]
    exact div_self (by exact_mod_cast (Nat.ne_of_gt (npos i)))
  positive:=pos
#print axioms naturalSequence
end KiwiLean.R404.Triangular.Shape
