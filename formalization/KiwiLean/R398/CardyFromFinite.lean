import KiwiLean.R398.CardyFiniteData

/-!
# Quantitative Cardy from finite switch comparisons

The smaller of the two independently obtained arm exponents works
for both interior and chart variation. For scales not separated
enough for the finite box comparison we only use the norm bound.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section


variable {V : Set Site} {dom : Domain V} {D : Pointed V} {z : Triple}
  {F : ℂ → ℂ} {ξ η K L : ℝ}

theorem FiniteData.interior_modulus (f : FiniteData D dom z F)
    (power : ∀ (c : Site) (a b : ℕ), 20 ≤ a → a ≤ b →
      (siteLaw critical).real (BoxArm c a b ∪ BoxArmBlack c a b) ≤ K * ((a:ℝ)/(b:ℝ))^ξ)
    (ep : 0 < η) (es : η ≤ 1) (le : η ≤ ξ) (kp : 0 < K)
    (base : 8192 ≤ L) (big : 8192*K ≤ L) : Grid.InteriorControl V F η L := by
  intro l d ll sep w room u v hu hv left right
  have lp : 0 < l := by linarith only [ll]
  have dp : 0 < d := by linarith only [ll,sep]
  have small : l/d ≤ 1 := (div_le_one dp).mpr (by linarith only [ll,sep])
  by_cases large : 4096*l ≤ d
  · obtain ⟨c,a,b,ha,ab,close,est⟩ := f.interior l d ll large w room u v hu hv left right
    have ap : 0 < (a:ℝ) := by exact_mod_cast (show 0 < a by omega)
    have bp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
    have ratio : (a:ℝ)/(b:ℝ) ≤ 1 := (div_le_one bp).mpr (by exact_mod_cast ab)
    have cmp := (rpow_le_rpow_of_exponent_ge (div_pos ap bp) ratio le).trans
      (rpow_le_rpow (by positivity) close ep.le)
    rw [mul_rpow (by norm_num) (by positivity)] at cmp
    have cap := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4096) es).trans_eq
      (rpow_one _)
    calc
      _ ≤ 2*(K*((a:ℝ)/(b:ℝ))^ξ) := est.trans (mul_le_mul_of_nonneg_left (power c a b ha ab)
        (by norm_num))
      _ ≤ 2*(K*(4096*(l/d)^η)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_left (cmp.trans
          (mul_le_mul_of_nonneg_right cap (by positivity))) kp.le
      _ = 8192*K*(l/d)^η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right big (by positivity)
  have bound : 2 ≤ 8192*(l/d) := by
    rw [← mul_div_assoc,le_div_iff₀ dp]
    linarith only [large]
  have raise := rpow_le_rpow_of_exponent_ge (div_pos lp dp) small es
  rw [rpow_one] at raise
  exact (norm_sub_le _ _).trans ((add_le_add (f.norm _ hu) (f.norm _ hv)).trans
    ((show (1:ℝ)+1 ≤ 2 by norm_num).trans (bound.trans
      (mul_le_mul base raise (by positivity) (by linarith only [base])))))

theorem FiniteObservable.discrete (h : FiniteObservable) : Discrete := by
  obtain ⟨M,build⟩ := h
  obtain ⟨ξ,K,xp,kp,box⟩ := critical_boxArm_power
  obtain ⟨θ,A,N,tp,ap,chart⟩ := critical_chartArm_power
  let η := min 1 (min ξ θ)
  let L := 8192+8192*K+2*A
  have ep : 0 < η := lt_min zero_lt_one (lt_min xp tp)
  have es : η ≤ 1 := min_le_left _ _
  have small : η ≤ min ξ θ := min_le_right _ _
  refine ⟨η,L,max 1 (max M N),ep,es,by unfold L;positivity,?_⟩
  intro V dom D hi z mid window
  obtain ⟨one,mn⟩ := max_le_iff.mp hi
  obtain ⟨m,n⟩ := max_le_iff.mp mn
  obtain ⟨F,f⟩ := build V dom D m z mid window
  refine ⟨F,⟨f.norm,f.lines,f.fourth,?_⟩,f.closed,
    f.interior_modulus box ep es (small.trans (min_le_left _ _)) kp
      (by unfold L;linarith) (by unfold L;linarith)⟩
  intro r low sm u hu i t ht arc close
  have le := chart V dom D n r low sm t
  have rp : 0 < r := (rpow_pos_of_pos (zero_lt_one.trans_le one) _).trans_le low
  have raise := rpow_le_rpow_of_exponent_ge rp (by linarith only [sm])
    (small.trans (min_le_right _ _))
  apply (f.boundary r low sm u hu i t ht arc close).trans
  apply (mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_assoc]
  exact mul_le_mul (by unfold L;linarith) raise (by positivity) (by unfold L;positivity)

theorem marked_of_finite (h : FiniteObservable) : MarkedCardy :=
  marked_of_discrete h.discrete

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
