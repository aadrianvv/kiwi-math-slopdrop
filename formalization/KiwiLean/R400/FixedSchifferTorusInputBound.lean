import KiwiLean.R400.FixedSchifferTorusMoment

/-!
# Parseval and a mixed derivative control the exact torus Fourier norm

For a rectangular profile and its first/mixed derivatives, the
actual Fourier coefficient of the mixed operator is the weighted
coefficient of the profile. The true Haar probability L² norm
bounds the ℓ² norm of the former coefficients by the sup norm.
Combine Parseval with the already checked weighted ℓ²-to-ℓ¹ bound.
-/

namespace KiwiLean.R400.FixedSchifferTorusInputBound

open Complex Set MeasureTheory
open scoped NNReal ENNReal lp
open FixedSchifferFourierNeumann FixedSchifferFourierWeight FixedSchifferFourierModes
open FixedSchifferTorusReadout FixedSchifferPeriodize FixedSchifferTorusMoment
open FixedSchifferAxisFourier FixedSchifferRectangleFourier
open UnitAddTorus
noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem posTwo : 0<(2:ℝ≥0∞).toReal := by norm_num

private def pairing (b : ℓ²(Fin 2→ℤ,ℂ)) : ℓ²(ModeIndex,ℂ) :=
  ⟨fun n => b (frequency n),by
    change Memℓp (fun n : ModeIndex => b (frequency n)) 2
    exact (memℓp_gen_iff posTwo).2 (frequency.summable_iff.2
      ((memℓp_gen_iff posTwo).1 b.2))⟩

private theorem pairing_norm (b : ℓ²(Fin 2→ℤ,ℂ)) : ‖pairing b‖=‖b‖ := by
  rw [lp.norm_eq_tsum_rpow posTwo,lp.norm_eq_tsum_rpow posTwo]
  congr 1
  exact frequency.tsum_eq (fun n : Fin 2→ℤ => ‖b n‖ ^ (2:ℝ≥0∞).toReal)

private theorem l2_coefficient_bound (G : C(UnitAddTorus (Fin 2),ℂ)) :
    ∃ b : ℓ²(ModeIndex,ℂ), (∀ n, b n=mFourierCoeff G (frequency n)) ∧ ‖b‖≤‖G‖ := by
  let μ : Measure (UnitAddTorus (Fin 2)) := volume
  let GL2 := G.toLp 2 μ ℂ
  let b₀ := (mFourierBasis (d:=Fin 2)).repr GL2
  let b := pairing b₀
  have coeff (n : ModeIndex) : b n=mFourierCoeff G (frequency n) := by
    change mFourierBasis.repr GL2 (frequency n) = _
    rw [mFourierBasis_repr]
    exact mFourierCoeff_toLp G _
  have op : ‖(ContinuousMap.toLp (E:=ℂ) 2 μ ℂ)‖≤1 := by
    simpa only [measureUnivNNReal,measure_univ,ENNReal.toNNReal_one,NNReal.coe_one,Real.one_rpow] using
      (ContinuousMap.toLp_norm_le (p:=2) (μ:=μ) (𝕜:=ℂ) (E:=ℂ))
  refine ⟨b,coeff,?_⟩
  change ‖pairing b₀‖≤‖G‖
  rw [pairing_norm,show ‖b₀‖=‖GL2‖ from (mFourierBasis (d:=Fin 2)).repr.norm_map _]
  exact ((ContinuousMap.toLp (E:=ℂ) 2 μ ℂ).le_opNorm G).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right op (norm_nonneg G))

private theorem mixed_continuous {f fx fy fxy : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (cx : Continuous fx.uncurry)
    (cy : Continuous fy.uncurry) (cxy : Continuous fxy.uncurry) :
    Continuous (addScaledX (addScaledX f fx) (addScaledX fy fxy)).uncurry :=
  (cf.add (continuous_const.mul cx)).add (continuous_const.mul (cy.add (continuous_const.mul cxy)))

theorem controlled_torus_l1_of_mixed_derivatives {a : ℝ} {f fx fy fxy : ℝ→ℝ→ℂ}
    (cf : Continuous f.uncurry) (cx : Continuous fx.uncurry)
    (cy : Continuous fy.uncurry) (cxy : Continuous fxy.uncurry)
    (dx : ∀ x y, HasDerivAt (fun u => f u y) (fx x y) x)
    (dy : ∀ x y, HasDerivAt (f x) (fy x y) y)
    (dxy : ∀ x y, HasDerivAt (fx x) (fxy x y) y)
    (zeroX : ∀ y, f a y=0 ∧ f (a+1) y=0)
    (zeroY : ∀ x, f x a=0 ∧ f x (a+1)=0)
    (zeroXY : ∀ x, fx x a=0 ∧ fx x (a+1)=0)
    (agree : MatchingSides a f)
    (auxAgree : MatchingSides a (addScaledX (addScaledX f fx) (addScaledX fy fxy))) :
    ∃ abs : Summable (fun n => ‖mFourierCoeff (periodize cf agree) n‖),
      ‖torusCoefficients (periodize cf agree) abs‖≤
        ‖inverseWeights‖*‖periodize (mixed_continuous cf cx cy cxy) auxAgree‖ := by
  have ca := mixed_continuous cf cx cy cxy
  let F := periodize cf agree
  let G := periodize ca auxAgree
  obtain ⟨b,coeff,bound⟩ := l2_coefficient_bound G
  have relation (n : ModeIndex) : b n=productWeight n*mFourierCoeff F (frequency n) := by
    rw [coeff]
    change mFourierCoeff (periodize ca auxAgree) (frequency n) =
      productWeight n*mFourierCoeff (periodize cf agree) (frequency n)
    rw [torus_coefficient_is_rectangle,torus_coefficient_is_rectangle]
    exact rectangle_mixed_multiplier cf cx cy cxy dx dy dxy zeroX zeroY zeroXY
  obtain ⟨A,Aeq,Abound⟩ := exists_l1_of_weighted_l2 b relation
  have Abs : Summable fun n => ‖mFourierCoeff F n‖ := frequency.summable_iff.1
    ((summable_coefficient_norm A).congr (fun n => congrArg norm (Aeq n)))
  refine ⟨Abs,?_⟩
  have exactA : torusCoefficients F Abs=A := by
    apply lp.ext
    funext n
    exact (Aeq n).symm
  change ‖torusCoefficients F Abs‖≤‖inverseWeights‖*‖G‖
  rw [exactA]
  exact Abound.trans (mul_le_mul_of_nonneg_left bound (norm_nonneg _))

end
end KiwiLean.R400.FixedSchifferTorusInputBound
