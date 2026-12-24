import KiwiLean.R404.GatePair

/-! A summable majorant for pairs of occupied gates. The exponent one
in the exterior suffices, as the two short shells each give 5/4. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Filter KiwiLean.R398.Arm Pivotal ArmMenger
open scoped Classical

variable {K : ℝ} (K1 : 1 ≤ K)
    (price : ∀ z : Site, ∀ s t : ℕ, 1 ≤ s → s ≤ t →
      phaseCost critical 2 z s t ≤ K*((s:ℝ)/t)^(5/4:ℝ))
include K1 price

private theorem short_shell_cost (z : Site) (d : ℕ) :
    (siteLaw critical).real (shortShell z d) ≤
      K * (32:ℝ)^(5/4:ℝ) * (1+(d:ℝ))^(-(5/4:ℝ)) := by
  have pos : 0 < 1+(d:ℝ) := by positivity
  rw [Real.rpow_neg pos.le,← div_eq_mul_inv,mul_div_assoc,← Real.div_rpow (by norm_num) pos.le]
  unfold shortShell
  split
  · have dp : 0 < ((d/8:ℕ):ℝ) := by exact_mod_cast (show 0 < d/8 by omega)
    apply (price z 2 _ (by omega) (by omega)).trans
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans K1)
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    rw [div_le_div_iff₀ dp pos]
    exact_mod_cast (show 2*(1+d) ≤ 32*(d/8) by omega)
  rw [probReal_univ]
  exact one_le_mul_of_one_le_of_one_le K1
    (Real.one_le_rpow ((one_le_div pos).mpr (by exact_mod_cast (show 1+d ≤ 32 by omega)))
      (by norm_num))

private theorem long_shell_cost (z : Site) (d h : ℕ) (hp : 1 ≤ h) :
    (siteLaw critical).real (longShell z d h) ≤ K * (2*(1+(d:ℝ))/(h:ℝ)) := by
  have pos : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  rw [← show ((2*(d+1):ℕ):ℝ) = 2*(1+(d:ℝ)) by push_cast; ring]
  unfold longShell
  split
  · rename_i le
    apply (price _ _ _ (by omega) le).trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_le_one (by positivity)
      ((div_le_one pos).mpr (by exact_mod_cast le)) (by norm_num)) (zero_le_one.trans K1)
  rw [probReal_univ]
  exact one_le_mul_of_one_le_of_one_le K1 ((one_le_div pos).mpr (by
    exact_mod_cast (show h ≤ 2*(d+1) by omega)))

def gatePairCost (K : ℝ) := (K * (32:ℝ)^(5/4:ℝ))^2 * (2*K)

theorem occupied_pair_cost {h : ℕ} (hp : 1 ≤ h) {x y : Site}
    (hx : x ∈ boxAround (hub3 h) h) (hy : y ∈ boxAround (hub3 h) h) :
    (siteLaw critical).real (occupiedGate h x ∩ occupiedGate h y) ≤
      gatePairCost K / h * shellDistance x y^(-(3/2:ℝ)) := by
  let d := latticeDist x y
  have low := short_shell_cost K1 price x d
  have hi := short_shell_cost K1 price y d
  have prod := mul_le_mul low hi measureReal_nonneg (measureReal_nonneg.trans low)
  apply ((occupied_pair hp hx hy).trans (mul_le_mul prod (long_shell_cost K1 price x d h hp)
    measureReal_nonneg ((mul_nonneg measureReal_nonneg measureReal_nonneg).trans prod))).trans_eq
  have power : (1+(d:ℝ))^(-(5/4:ℝ)) * (1+(d:ℝ))^(-(5/4:ℝ)) * (1+(d:ℝ)) =
      (1+(d:ℝ))^(-(3/2:ℝ)) := by
    have dp : 0 < 1+(d:ℝ) := by positivity
    rw [← Real.rpow_add dp, ← Real.rpow_add_one dp.ne']
    norm_num
  change _ = _ * (1+(d:ℝ))^(-(3/2:ℝ))
  rw [← power,gatePairCost]
  ring

theorem occupied_row_cost {h : ℕ} (hp : 1 ≤ h) (A : Finset Site)
    (sub : (A : Set Site) ⊆ boxAround (hub3 h) h) {x : Site} (hx : x ∈ A) :
    ∑ y ∈ A, (siteLaw critical).real (occupiedGate h x ∩ occupiedGate h y) ≤
      (2*gatePairCost K * radialBudget (3/2)) * (2:ℝ)^(-(1/2:ℝ)) * (h:ℝ)^(-(1/2:ℝ)) := by
  have inc : (A:Set Site) ⊆ boxAround x (2*h) := by
    intro y hy
    have b := latticeDist_triangle x (hub3 h) y
    rw [latticeDist_comm x (hub3 h)] at b
    have l : latticeDist (hub3 h) x ≤ h := sub hx
    have r : latticeDist (hub3 h) y ≤ h := sub hy
    change latticeDist x y ≤ _
    omega
  have kp := zero_le_one.trans K1
  have hh : 0 < (h:ℝ) := Nat.cast_pos.mpr hp
  have count := anchored_bulk_sum A x (by omega) inc
    (fun y => (siteLaw critical).real (occupiedGate h x ∩ occupiedGate h y))
    (C:=2*gatePairCost K) (by unfold gatePairCost; positivity) (fun y hy => by
      apply (occupied_pair_cost K1 price hp (sub hx) (sub hy)).trans_eq
      push_cast; field_simp)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2)
    (Nat.cast_nonneg h)] at count
  exact count.trans_eq (by ring)

#print axioms occupied_row_cost
end KiwiLean.R404.Triangular.Nolin.Gates
