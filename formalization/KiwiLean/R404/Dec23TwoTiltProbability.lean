import KiwiLean.R404.Dec23TwoTiltMultiplier
/-! An actual, all-animal relative Lipschitz bound, with no additive
remainder, expressed in terms of just two nearby true size atoms. -/
noncomputable section
namespace KiwiLean.R404.Triangular
open Real Set Filter MeasureTheory KiwiLean.R398.Arm AnimalTilt
open scoped ENNReal Topology

private def lipHalf (n m:ℕ):ℝ:=(1/2:ℝ)^n*(1/2:ℝ)^m

private theorem lip_bernoulli_sum {n:ℕ} (hn:0<n)(v:ℝ)(hv:|v|≤1):
    HasSum (fun a:Animal n=>ratio n (animalBoundary a.val).card v*lipHalf n (animalBoundary a.val).card)
           (fullVolumeMass (animalProbability v hv) n):=by
  apply (hasSum_animal_size_law (animalProbability v hv) hn).congr_fun
  intro a
  change _=((1+v)/2)^n*(1-(1+v)/2)^(animalBoundary a.val).card
  rw [show (1+v)/2=(1+v)*(1/2) by ring,show 1-(1+v)*(1/2)=(1-v)*(1/2) by ring,mul_pow,mul_pow]
  unfold ratio lipHalf
  ring

theorem central_weighted_lipschitz {n:ℕ} (hn:0<n) {t u:ℝ}
    (tp:0<t) (th:t≤1/2)(ut:|u|≤t):
    let wt:|t|≤1:=by rw [abs_of_pos tp];linarith
    let wm:|-t|≤1:=by rw [abs_neg,abs_of_pos tp];linarith
    let wu:|u|≤1:=ut.trans (by linarith)
    |fullVolumeMass (animalProbability u wu) n-fullVolumeMass critical n| ≤
      ((|u|/t)*Real.exp (40*(n:ℝ)*t^2))*
        (fullVolumeMass (animalProbability t wt) n+fullVolumeMass (animalProbability (-t) wm) n) := by
  intro wt wm wu
  let Q:=fullVolumeMass (animalProbability u wu) n
  let D:ℝ:=(|u|/t)*Real.exp (40*(n:ℝ)*t^2)
  have U:=lip_bernoulli_sum hn u wu
  have P:=lip_bernoulli_sum hn t wt
  have M:=lip_bernoulli_sum hn (-t) wm
  have R: HasSum (fun a:Animal n=>lipHalf n (animalBoundary a.val).card) (fullVolumeMass critical n):=by
    simpa only [lipHalf,critical,show 1-(1/2:ℝ)=1/2 by norm_num] using hasSum_animal_size_law critical hn
  have localBound(a:Animal n): |ratio n (animalBoundary a.val).card u-1| ≤
       D*(ratio n (animalBoundary a.val).card t+ratio n (animalBoundary a.val).card (-t)):=
    ratio_relative_lipschitz (show (animalBoundary a.val).card≤9*n from
      (animalBoundary_card_le _).trans_eq (congrArg (9*·) a.property.1)) tp th ut
  have nonneg(a:Animal n):0≤lipHalf n (animalBoundary a.val).card:=by unfold lipHalf;positivity
  have plus:=((P.add M).mul_left D)
  refine abs_le.mpr ⟨?_,?_⟩
  · have neg: fullVolumeMass critical n-Q ≤ D*(fullVolumeMass (animalProbability t wt) n+fullVolumeMass (animalProbability (-t) wm) n):=by
      apply hasSum_le _ (R.sub U) plus
      intro a
      have l:= mul_le_mul_of_nonneg_right (abs_le.mp (localBound a)).1 (nonneg a)
      linarith only [l]
    dsimp only [Q,D] at neg
    linarith only [neg]
  · apply hasSum_le _ (U.sub R) plus
    intro a
    have l:=mul_le_mul_of_nonneg_right (abs_le.mp (localBound a)).2 (nonneg a)
    linarith only [l]

#print axioms central_weighted_lipschitz
end KiwiLean.R404.Triangular