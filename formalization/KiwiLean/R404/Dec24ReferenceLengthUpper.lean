import KiwiLean.R404.Dec24FourWordLower
import KiwiLean.R404.Dec24NolinStripSource
/-! The other half of Nolin (7.13) now gives the missing upper bound on the
characteristic length T, with no identification of limiting four-arm
constants on disks and axial squares. Uniformity includes the endpoint
of any smaller punctured neighborhood. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory Clock
def PublishedUpperProduct (ε η G:ℝ)(free:Bool):Prop :=
  ∀ p:Bias, (p:ℝ)≠1/2→|(p:ℝ)-1/2|≤η→
    |(p:ℝ)-1/2| *(nolinLength ε p:ℝ)^2*
      (siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord free (nolinLength ε p))≤G

theorem reference_length_upper {ε η G d:ℝ}{free:Bool}(dp:0<d)(Gp:0<G)
    (sharp:PowerOrder (fun R=>Clock.weight (diskExit R)) d)(upper:PublishedUpperProduct ε η G free):
    ∃ C:ℝ,0<C ∧ ∀ p:Bias,(p:ℝ)≠1/2→|(p:ℝ)-1/2|≤η→
      (nolinLength ε p:ℝ)≤C*|(p:ℝ)-1/2|^(-(4/3:ℝ)) := by
  obtain ⟨b,bp,low⟩:=uniform_four_lower free dp sharp
  let C:=max 1 ((G/b)^(4/3:ℝ))
  have C1:1≤C:=le_max_left _ _
  refine ⟨C,zero_lt_one.trans_le C1,?_⟩
  intro p off near
  let n:=nolinLength ε p
  let h:=|(p:ℝ)-1/2|
  have hp:0<h:=abs_pos.mpr (sub_ne_zero.mpr off)
  have h1:h≤1:=abs_le.mpr ⟨by linarith [p.2.1],by linarith [p.2.2]⟩
  change (n:ℝ)≤C*h^(-(4/3:ℝ))
  by_cases big:2≤n
  · have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have same:(n:ℝ)^(5/4:ℝ)*(n:ℝ)^(3/4:ℝ)=(n:ℝ)^2:=by rw [←Real.rpow_add np];norm_num
    have U:=upper p off near
    change h*(n:ℝ)^2*(siteLaw KiwiLean.R398.Arm.critical).real (fourOriginWord free n)≤G at U
    have V:=mul_le_mul_of_nonneg_right (low n big) (mul_nonneg hp.le (Real.rpow_nonneg np.le (3/4:ℝ)))
    rw [←same] at U
    have Z:(n:ℝ)^(3/4:ℝ)≤(G/b)/h:=by
      apply (le_div_iff₀ hp).mpr
      apply (le_div_iff₀ bp).mpr
      nlinarith only [V,U]
    have K:= (Real.le_rpow_inv_iff_of_pos np.le (div_nonneg (div_nonneg Gp.le bp.le) hp.le)
      (by norm_num:0<(3/4:ℝ))).mpr Z
    rw [show (3/4:ℝ)⁻¹=4/3 by norm_num,Real.div_rpow (div_nonneg Gp.le bp.le) hp.le,
      div_eq_mul_inv,←Real.rpow_neg hp.le] at K
    exact K.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hp.le _))
  · have small:(n:ℝ)≤1:=by exact_mod_cast (show n≤1 by omega)
    have hT:1≤h^(-(4/3:ℝ)):=by
      simpa only [Real.one_rpow] using (Real.rpow_le_rpow_of_nonpos hp h1 (by norm_num:-(4/3:ℝ)≤0))
    exact small.trans (one_le_mul_of_one_le_of_one_le C1 hT)
#print axioms reference_length_upper
end KiwiLean.R404.Triangular.OrdinaryArms
