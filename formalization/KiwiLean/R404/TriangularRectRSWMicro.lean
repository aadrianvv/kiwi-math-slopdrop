
import KiwiLean.R404.TriangularRectPivotalSum
import KiwiLean.R404.TriangularRectRSWGlue
import KiwiLean.R398.StripRSWUnconditional

/-! # Near-critical strip probability from the finite crossing derivative

The only scaling hypothesis below is the literal three/four-arm
upper bound on the scale being crossed. At smaller relative scales,
Russo's identity and the R^(3/4) sum quantitative bound preserve the
strictly positive exact critical 803-by-1 crossing probability. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Classical
noncomputable section

theorem RectArmPower.mono {p : Set.Icc (0:ℝ) 1} {L M : ℕ} {K : ℝ}
    (H : RectArmPower p M K) (h : L≤M) : RectArmPower p L K where
  constant := H.constant
  four x t ht hL := H.four x t ht (hL.trans h)
  three x s t hs hst hL := H.three x s t hs hst (hL.trans h)
  threeFlip x s t hs hst hL := H.threeFlip x s t hs hst (hL.trans h)

theorem exact_stripCross (n : ℕ) : stripCross n = horizontalRect 0 0 (803*n) n := by
  have hs : strip n = axisRectangle 0 0 (803*n) n := by
    ext z
    simp only [strip,axisRectangle,mem_ofPred_eq,mem_prod,mem_Icc,zero_add,and_assoc]
  simp [stripCross,horizontalRect,hs]

theorem stripWindow_of_russo {p : Set.Icc (0:ℝ) 1} {K q : ℝ} (K1 : 1≤K)
    (crit : StripRSW q) {m L : ℕ} (size : 803*m≤L)
    (diff : |(p:ℝ)-1/2| *rectRussoConstant K*(804*(m:ℝ))^(3/4:ℝ)≤q/2)
    (arms : ∀ u : Set.Icc (0:ℝ) 1, (u:ℝ)∈Ioo (min (p:ℝ) (1/2)) (max (p:ℝ) (1/2)) →
      RectArmPower u L K) :
    StripWindow p (q/2) m := by
  refine ⟨by linarith only [crit.pos],?_⟩
  intro n hn hnm
  have hmax : max (803*n) n = 803*n := max_eq_left (by omega)
  have deps (u : Set.Icc (0:ℝ) 1) (hu : (u:ℝ)∈Ioo (min (critical:ℝ) (p:ℝ)) (max (critical:ℝ) (p:ℝ))) :
      RectArmPower u (max (803*n) n) K := by
    change (u:ℝ)∈Ioo (min (1/2) (p:ℝ)) (max (1/2) (p:ℝ)) at hu
    exact (arms u (by simpa only [min_comm (p:ℝ),max_comm (p:ℝ)] using hu)).mono
      (by rw [hmax]; exact (Nat.mul_le_mul_left _ hnm).trans size)
  have d := rect_crossing_probability_difference (w:=803*n) (h:=n) (by omega) (by omega)
    le_rfl (by omega) critical p deps
  change _ ≤ |(p:ℝ)-1/2| *rectRussoConstant K*(((max (803*n) n:ℕ):ℝ) +1)^(3/4:ℝ) at d
  have b : ((max (803*n) n:ℕ):ℝ)+1≤804*(m:ℝ) := by
    exact_mod_cast (show max (803*n) n+1≤804*m by omega)
  have C := rectRussoConstant_pos (show 0<K by linarith only [K1])
  have d' := d.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) b (by norm_num))
    (mul_nonneg (abs_nonneg _) C.le)).trans diff)
  have a := crit.lower n hn
  rw [exact_stripCross] at a
  linarith only [(abs_le.mp d').1,a]

theorem exists_stripWindow_scale {Λ K B : ℝ} (Λ0 : 0≤Λ) (K1 : 1≤K) (B0 : 0<B) :
    ∃ δ q : ℝ, 0<δ ∧ 0<q ∧ 803*δ≤B ∧
      ∀ {R : ℝ}, 1≤δ*R → ∀ {p : Set.Icc (0:ℝ) 1},
      |(p:ℝ)-1/2| ≤Λ*R^(-(3/4:ℝ)) →
      (∀ u : Set.Icc (0:ℝ) 1,
        (u:ℝ)∈Ioo (min (p:ℝ) (1/2)) (max (p:ℝ) (1/2)) → RectArmPower u ⌊B*R⌋₊ K) →
      StripWindow p q ⌊δ*R⌋₊ := by
  obtain ⟨q,crit⟩ := critical_stripRSW
  let C := rectRussoConstant K
  have C0 : 0<C := rectRussoConstant_pos (by linarith only [K1])
  let D := (Λ+1)*C*(804:ℝ)^(3/4:ℝ)
  have D0 : 0<D := by
    unfold D
    positivity
  have q0 := crit.pos
  let d := (q/(2*D))^(4/3:ℝ)
  let δ := min (B/803) d
  have d0 : 0<d := by unfold d;positivity
  have δ0 : 0<δ := lt_min (by positivity) d0
  have δB : 803*δ≤B := by
    have H := min_le_left (B/803) d
    change δ≤B/803 at H
    linarith only [H]
  refine ⟨δ,q/2,δ0,by positivity,δB,?_⟩
  intro R hR p near arms
  have R0 : 0<R := by
    by_contra! h
    linarith only [hR,mul_nonpos_of_nonneg_of_nonpos δ0.le h]
  let m := ⌊δ*R⌋₊
  let L := ⌊B*R⌋₊
  have mm : (m:ℝ)≤δ*R := Nat.floor_le (by positivity)
  have sz : 803*m≤L := by
    apply (Nat.le_floor_iff (by positivity : 0≤B*R)).mpr
    push_cast
    calc
      _ ≤ 803*(δ*R) := mul_le_mul_of_nonneg_left mm (by norm_num)
      _ = (803*δ)*R := by ring
      _ ≤ B*R := mul_le_mul_of_nonneg_right δB R0.le
  have mB : 804*(m:ℝ)≤(804*δ)*R := by linarith only [mm]
  have dpow : δ^(3/4:ℝ)≤q/(2*D) := by
    have e : d^(3/4:ℝ)=q/(2*D) := by
      unfold d
      rw [← Real.rpow_mul (by positivity : 0≤q/(2*D)),show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
    rw [← e]
    exact Real.rpow_le_rpow δ0.le (min_le_right _ _) (by norm_num)
  apply stripWindow_of_russo K1 crit sz _ arms
  calc
    |(p:ℝ)-1/2| *C*(804*(m:ℝ))^(3/4:ℝ) ≤
        (Λ+1)*R^(-(3/4:ℝ))*C*((804*δ)*R)^(3/4:ℝ) := by
      have N := near.trans (mul_le_mul_of_nonneg_right (by linarith : Λ≤Λ+1)
        (Real.rpow_nonneg R0.le _))
      exact mul_le_mul (mul_le_mul_of_nonneg_right N C0.le)
        (Real.rpow_le_rpow (by positivity) mB (by norm_num))
        (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = D*δ^(3/4:ℝ) := by
      rw [Real.mul_rpow (by positivity : 0≤804*δ) R0.le,
        Real.mul_rpow (by norm_num : (0:ℝ)≤804) δ0.le]
      have e : R^(-(3/4:ℝ))*R^(3/4:ℝ)=1 := by rw [← Real.rpow_add R0,neg_add_cancel,Real.rpow_zero]
      calc
        _ = D*δ^(3/4:ℝ)*(R^(-(3/4:ℝ))*R^(3/4:ℝ)) := by unfold D;ring
        _ = _ := by rw [e,mul_one]
    _ ≤ q/2 := by
      have F := mul_le_mul_of_nonneg_left dpow D0.le
      convert F using 1
      field_simp

#print axioms stripWindow_of_russo
#print axioms exists_stripWindow_scale

end
end KiwiLean.R404.Triangular.RectPivotal

