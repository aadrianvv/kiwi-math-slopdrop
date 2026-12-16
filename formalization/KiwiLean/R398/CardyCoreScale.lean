import KiwiLean.R398.CardyCore

/-!
# Compatible physical and angular scales

Use the physical correction exponents with b = ξ/40. The actual
chart is shrunk by m^(-b/1024); the spare factor m^b absorbs all
constants from the weak distortion estimate.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def bias (ξ : ℝ) := ξ/40
def margin (ξ : ℝ) := bias ξ / 1024
def sidePower (ξ : ℝ) := margin ξ * ξ
def insetPower (ξ : ℝ) := sidePower ξ / 2
def innerPower (ξ : ℝ) := insetPower ξ * ξ

def shrinkage (ξ m : ℝ) := m^(-margin ξ)
def inset (ξ m : ℝ) := m^(-insetPower ξ)
def physical (ξ m : ℝ) := m^(1-2*bias ξ)
def outer (ξ m : ℝ) := m^(1+2*bias ξ)
def sample (ξ m : ℝ) := m^(1-ξ/2)

structure Budget (ξ m : ℝ) : Prop where
  pos : 0 < ξ
  sub : ξ ≤ 1
  one : 1 ≤ m
  lower : 100 * physical ξ m ≤ m/1024*(shrinkage ξ m/2)^(1024:ℝ)
  upper : 2048*m*(shrinkage ξ m/2)^(-(1024:ℝ)) < outer ξ m
  sample_large : 100 ≤ sample ξ m
  sample_small : 100*sample ξ m ≤ physical ξ m
  fine : tileConstant*m^(-holder) ≤ shrinkage ξ m / 100
  tiny : inset ξ m ≤ 1/10000

variable {ξ m : ℝ}

theorem bias_pos (xp : 0 < ξ) : 0 < bias ξ := by unfold bias;positivity
theorem margin_pos (xp : 0 < ξ) : 0 < margin ξ := by unfold margin bias;positivity
theorem side_pos (xp : 0 < ξ) : 0 < sidePower ξ := mul_pos (margin_pos xp) xp
theorem inset_pos (xp : 0 < ξ) : 0 < insetPower ξ := half_pos (side_pos xp)
theorem inner_pos (xp : 0 < ξ) : 0 < innerPower ξ := mul_pos (inset_pos xp) xp

theorem shrink_identity (mp : 0 < m) (ξ : ℝ) :
    (shrinkage ξ m/2)^(1024:ℝ) = (2:ℝ)^(-(1024:ℝ))/m^(bias ξ) := by
  rw [shrinkage,div_rpow (by positivity) (by norm_num),← rpow_mul mp.le,
    show -margin ξ * 1024 = -bias ξ by unfold margin;ring,
    rpow_neg mp.le,rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem huge_core (mp : 0 < m)
    (huge : 100*2048*(2:ℝ)^(1024:ℝ) < m^(bias ξ)) :
    100 * physical ξ m ≤ m/1024*(shrinkage ξ m/2)^(1024:ℝ) ∧
    2048*m*(shrinkage ξ m/2)^(-(1024:ℝ)) < outer ξ m := by
  have two : m^(2*bias ξ) = m^(bias ξ)*m^(bias ξ) := by
    rw [two_mul,rpow_add mp]
  have sp : 0 < shrinkage ξ m/2 := div_pos (rpow_pos_of_pos mp _) (by norm_num)
  rw [physical,outer,rpow_sub mp,rpow_add mp,rpow_one,two,rpow_neg sp.le,
    shrink_identity mp,rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  have p := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) (1024:ℝ)
  constructor
  · field_simp
    exact (mul_le_mul_of_nonneg_right (by norm_num : (100:ℝ)*1024 ≤ 100*2048) p.le).trans huge.le
  · field_simp
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2048:ℝ) ≤ 100*2048) p.le).trans_lt huge

theorem eventually_ratio {a b C : ℝ} (le : a < b) :
    ∀ᶠ m : ℝ in atTop, C * m^a ≤ m^b := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr le)).eventually (eventually_ge_atTop C)] with x xp h
  rw [rpow_sub xp] at h
  exact (le_div_iff₀ (rpow_pos_of_pos xp _)).mp h

theorem eventually_budget (xp : 0 < ξ) (xs : ξ ≤ 1) :
    ∀ᶠ m : ℝ in atTop, Budget ξ m := by
  have ex : 0 < 1-ξ/2 := by linarith
  have le : 1-ξ/2 < 1-2*bias ξ := by unfold bias;linarith
  have tight : -holder < -margin ξ := by unfold margin bias holder;linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (bias_pos xp)).eventually
      (eventually_gt_atTop (100*2048*(2:ℝ)^(1024:ℝ))),
    (tendsto_rpow_atTop ex).eventually (eventually_ge_atTop 100),
    eventually_ratio (C := 100) le,
    eventually_ratio (C := 100*tileConstant) tight,
    (tendsto_rpow_neg_atTop (inset_pos xp)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/10000))] with x one huge big small fine tiny
  have cmp := huge_core (zero_lt_one.trans_le one) huge
  refine ⟨xp,xs,one,cmp.1,cmp.2,big,small,?_,tiny⟩
  unfold shrinkage
  linarith only [fine]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
