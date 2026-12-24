import KiwiLean.R404.Dec24ShapeReferenceSequence
import KiwiLean.R404.Dec24ShapeNaturalExponential
/-! An actual family of infinite-volume mass-one shape limits inherits
a *common* exponential support envelope on every compact raw-parameter
window. Applying a different nonuniform bound at each z would not give
continuity of moments. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem common_limit_uniform_exponential {Λ:ℝ} (tail:CompactRadiusTail Λ 1 1)(llt:ScalarLLT)
    (Q:ℝ→ProbabilityMeasure (FiniteMeasure (ℝ×ℝ)))
    (common:∀z:ℝ,∀s:ShapeExactSequence z 1,Tendsto s.law atTop (𝓝 (Q z))):
    ∃A:ℝ,1≤A ∧ ∀z:ℝ, |z|≤Λ → ∀k:ℕ,(Q z:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
      ENNReal.ofReal (A*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
  obtain ⟨A,hA,h⟩:=actual_natural_exponential tail
  refine ⟨A,hA,?_⟩
  intro z hz
  obtain ⟨s,hb,hs,hg⟩:=exists_shapeReferenceSequence llt z 1 zero_lt_one
  have nvol (i:ℕ):(s.n i:ℝ)=(s.R i)^volumeExponent:=by
    have H:=(div_eq_iff (Real.rpow_pos_of_pos (s.positiveR i) _).ne').mp (hs i)
    simpa only [one_mul] using H
  have eq (i:ℕ) : shapeNaturalScale (s.n i)=s.R i:=by
    rw [shapeNaturalScale,nvol,←Real.rpow_mul (s.positiveR i).le,mul_one_div_cancel volumeExponent_pos.ne',Real.rpow_one]
  have ng:Tendsto s.n atTop atTop:=by
    apply tendsto_atTop.2
    intro N
    filter_upwards [eventually_ge_atTop N] with i hi
    have H:=hg i
    rw [one_mul,←nvol] at H
    exact hi.trans (by exact_mod_cast (show (i:ℝ)≤(s.n i:ℝ) by linarith))
  have raw (i:ℕ):|((s.p i:ℝ)-1/2)*(s.n i:ℝ)^(36/91:ℝ)|≤Λ:=by
    have E:(s.R i)^(3/4:ℝ)=(s.n i:ℝ)^(36/91:ℝ):=by
      rw [←eq,shapeNaturalScale,←Real.rpow_mul (Nat.cast_nonneg _)]
      norm_num [volumeExponent]
    rw [←E,hb]
    exact hz
  have H:∀ᶠ i:ℕ in atTop,∀k:ℕ,(s.law i:Measure (FiniteMeasure (ℝ×ℝ))) (shapeGood k)ᶜ≤
      ENNReal.ofReal (A*Real.exp (-(shapeRate/4)*(k:ℝ))):=by
    filter_upwards [ng.eventually h] with i hi
    simpa only [ShapeExactSequence.law,eq] using hi (s.p i) (raw i) (s.positive i)
  obtain ⟨N,hN⟩:=eventually_atTop.mp H
  have W:Tendsto (fun i=>s.law (i+N)) atTop (𝓝 (Q z)) :=
    (tendsto_add_atTop_iff_nat N).mpr (common z s)
  exact fun k=>shapeGood_tail_limit W k fun i=>hN (i+N) (by omega) k
#print axioms common_limit_uniform_exponential
end KiwiLean.R404.Triangular.Shape
