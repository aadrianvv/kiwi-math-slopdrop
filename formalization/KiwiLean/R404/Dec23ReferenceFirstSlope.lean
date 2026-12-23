import KiwiLean.R404.Dec23UniformLocalUpperCore
import KiwiLean.R404.Dec23ReferenceInputs

/-! Uniform first point-difference bound at every actual characteristic
radius T. Bounded T uses only 0≤probability≤1; unbounded T uses at most
the unit-aperture Fisher bound. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem reference_slope_of_first (upper:UniformLocalUpper 1 1 1):
    ∃D:ℝ,0≤D ∧ ∀p:Icc (0:ℝ) 1,(p:ℝ)≠1/2→∀k:ℕ,(referenceRadius p)^volumeExponent≤(k:ℝ)→
      |diff 1 (fullVolumeMass p) k|≤D*(referenceRadius p)^(-armExponent)/((referenceRadius p)^volumeExponent)^2:=by
  obtain ⟨B,hB,large⟩:=upper
  obtain ⟨J,H⟩:=eventually_atTop.mp large
  let e:=armExponent+volumeExponent*2
  have e0:0≤e:=by norm_num [e,volumeExponent,armExponent]
  let J':=max 1 J
  let D:=max B (J'^e)
  refine ⟨D,hB.trans (le_max_left _ _),?_⟩
  intro p pc k scale
  let T:=referenceRadius p
  have tp:0<T:=zero_lt_one.trans_le (referenceRadius_ge_one p pc)
  let f:=diff 1 (fullVolumeMass p) k
  have cov:T^e*|f|≤D:=by
    by_cases big:J≤T
    · have near:|(p:ℝ)-(critical:ℝ)|≤1*T^(-(3/4:ℝ)):=by
        dsimp only [T,referenceRadius]
        rw [←Real.rpow_mul (abs_nonneg _),show (-(4/3:ℝ))*(-(3/4:ℝ))=1 by norm_num,Real.rpow_one,one_mul]
        rfl
      have idx:⌊T^volumeExponent*1⌋₊≤k:=by
        rw [mul_one]
        exact_mod_cast (Nat.floor_le (Real.rpow_nonneg tp.le _)).trans scale
      have u:=H T big p near k idx
      exact (show T^e*|f|≤B by simpa only [e,Nat.cast_one,one_add_one_eq_two] using u).trans (le_max_left _ _)
    · have d:|f|≤1:=by
        change |fullVolumeMass p (k+1)-fullVolumeMass p k|≤1
        exact abs_le.mpr ⟨by linarith only [show (0:ℝ)≤fullVolumeMass p (k+1) from measureReal_nonneg,show fullVolumeMass p k≤1 from measureReal_le_one],
          by linarith only [show (0:ℝ)≤fullVolumeMass p k from measureReal_nonneg,show fullVolumeMass p (k+1)≤1 from measureReal_le_one]⟩
      exact (mul_le_of_le_one_right (Real.rpow_nonneg tp.le _) d).trans
        ((Real.rpow_le_rpow tp.le ((le_of_not_ge big).trans (le_max_right _ _)) e0).trans (le_max_right _ _))
  have te:T^e=T^armExponent*(T^volumeExponent)^2:=by
    dsimp only [e];rw [Real.rpow_add tp,Real.rpow_mul tp.le,Real.rpow_two]
  have tepos:0<T^e:=Real.rpow_pos_of_pos tp _
  have bound:|f|≤D/(T^e):=(le_div_iff₀ tepos).mpr ((mul_comm _ _).trans_le cov)
  rw [te] at bound
  change |f|≤D*T^(-armExponent)/(T^volumeExponent)^2
  rw [Real.rpow_neg tp.le];convert bound using 1 <;> ring

#print axioms reference_slope_of_first
end KiwiLean.R404.Triangular.RecordCross
end
