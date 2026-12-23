import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23PhysicalStripRusso
noncomputable section
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal
theorem finite_radius_budget {C Λ b₀ e:ℝ} (C0:0≤C) (Λ0:0≤Λ) (b0:0<b₀) (e0:0<e):
    ∃ b:ℝ,0<b ∧ b≤b₀ ∧ Λ*C*b^(3/4:ℝ)≤e := by
  let L:=Λ*C+1
  let b:=min b₀ ((e/L)^(4/3:ℝ))
  have Lp:0<L:=by unfold L; positivity
  have bpos:0<b:=lt_min b0 (Real.rpow_pos_of_pos (div_pos e0 Lp) _)
  have pay:b^(3/4:ℝ)≤e/L:=by
    calc _ ≤ ((e/L)^(4/3:ℝ))^(3/4:ℝ):=Real.rpow_le_rpow bpos.le (min_le_right _ _) (by norm_num)
         _ = _ := by rw [←Real.rpow_mul (div_pos e0 Lp).le,show (4/3:ℝ)*(3/4)=1 by norm_num,Real.rpow_one]
  refine ⟨b,bpos,min_le_left _ _,?_⟩
  exact (mul_le_mul (by unfold L; linarith : Λ*C≤L) pay (Real.rpow_nonneg bpos.le _) Lp.le).trans_eq (by field_simp [Lp.ne'])

theorem strip_clip {p:Icc (0:ℝ) 1} {q:ℝ} {m:ℕ} (h:StripWindow p q m):
    StripWindow p (min q 1) m := ⟨lt_min h.pos zero_lt_one,fun n a b=>(min_le_left _ _).trans (h.lower n a b)⟩

#print axioms finite_radius_budget
end KiwiLean.R404.Triangular
