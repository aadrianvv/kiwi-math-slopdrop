import KiwiLean.R404.GateJointPivot
import KiwiLean.R404.Dec23AnchoredBulkSummation

/-! Sum the pair charges. The annular exponent one is enough in the
bulk, since the two single-site prices contribute exponent 5/2. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory Function RectPivotal Pivotal ArmMenger
open scoped Classical

variable {n : ℕ} {x : Site} {K L : ℝ} {p : Icc (0:ℝ) 1}

def annularUpper (p : Icc (0:ℝ) 1) (n : ℕ) (L : ℝ) : Prop :=
  ∀ s : ℕ, 1 ≤ s → s ≤ n → phaseCost p 2 (hub n) s n ≤ L * ((s:ℝ)/n)

def innerCost (K : ℝ) := K * (16:ℝ)^(5/4:ℝ)
def bulkCost (K L : ℝ) := (innerCost K)^2 * (2*L)

private theorem local_price (H : RectArmPower p (4*n) K) (z : Site) {d : ℕ}
    (small : 2*d ≤ 3*n) :
    (siteLaw p).real (localFour z d) ≤ innerCost K * (1+(d:ℝ))^(-(5/4:ℝ)) := by
  have K0 := zero_le_one.trans H.constant
  have pos : 0 < 1+(d:ℝ) := by positivity
  unfold localFour innerCost
  rw [mul_assoc]
  split
  · rename_i big
    have le : (1+(d:ℝ))/16 ≤ ((d/8:ℕ):ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
      exact_mod_cast (show 1+d ≤ d/8*16 by omega)
    exact (H.four _ _ (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_left (negative_power_of_div_le pos (by norm_num) (by norm_num) le) K0)
  · have le : (1+(d:ℝ))/16 ≤ 1 := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 16)]
      exact_mod_cast (show 1+d ≤ 1*16 by omega)
    have pay := negative_power_of_div_le pos (by norm_num : (0:ℝ)<16)
      (by norm_num : (0:ℝ) ≤ 5/4) le
    rw [Real.one_rpow] at pay
    rw [probReal_univ]
    exact one_le_mul_of_one_le_of_one_le H.constant pay

private theorem outer_price (np : 1 ≤ n) (L1 : 1 ≤ L) (outer : annularUpper p n L) (d : ℕ) :
    (siteLaw p).real (outerFour n d) ≤ L * (2*(1+(d:ℝ))/(n:ℝ)) := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  unfold outerFour
  split
  · rename_i big
    have eq : ((2*(d+1):ℕ):ℝ) = 2*(1+(d:ℝ)) := by push_cast; ring
    rw [← eq]
    exact outer _ (by omega) big
  rw [probReal_univ]
  apply one_le_mul_of_one_le_of_one_le L1
  rw [le_div_iff₀ pos,one_mul]
  exact_mod_cast (show n ≤ 2*(1+d) by omega)

theorem near_price (np : 1 ≤ n) (H : RectArmPower p (4*n) K) (L1 : 1 ≤ L)
    (outer : annularUpper p n L) (near : 2*latticeDist (hub n) x ≤ 3*n) :
    (siteLaw p).real (changeAt n x) ≤
      (bulkCost K L / (n:ℝ)) * shellDistance (hub n) x^(-(3/2:ℝ)) := by
  let d := latticeDist (hub n) x
  have pay := near_product np p near
  have low := local_price H (hub n) near
  have hi := local_price H x near
  have prod := mul_le_mul low hi measureReal_nonneg (measureReal_nonneg.trans low)
  apply (pay.trans (mul_le_mul prod (outer_price np L1 outer d)
    measureReal_nonneg ((mul_nonneg measureReal_nonneg measureReal_nonneg).trans prod))).trans_eq
  have power : (1+(d:ℝ))^(-(5/4:ℝ)) * (1+(d:ℝ))^(-(5/4:ℝ)) * (1+(d:ℝ)) =
      (1+(d:ℝ))^(-(3/2:ℝ)) := by
    have dp : 0 < 1+(d:ℝ) := by positivity
    rw [← Real.rpow_add dp, ← Real.rpow_add_one dp.ne']
    norm_num
  change _ = _ * (1+(d:ℝ))^(-(3/2:ℝ))
  rw [← power,bulkCost]
  unfold d
  ring

def jointBudget (K L : ℝ) : ℝ :=
  (2*bulkCost K L * radialBudget (3/2)) * (2:ℝ)^(-(1/2:ℝ)) +
    K * (8:ℝ)^(5/4:ℝ) * rectRussoConstant K * (5:ℝ)^(3/4:ℝ)

theorem cost_sum (np : 4 ≤ n) (H : RectArmPower p (4*n) K) (L1 : 1 ≤ L)
    (outer : annularUpper p n L) :
    physicalPositiveMass (axisRectangle 0 0 (4*n) (4*n)) (axisRectangle_finite ..) (central n) p ≤
      jointBudget K L * (n:ℝ)^(-(1/2:ℝ)) := by
  let : Fintype (axisRectangle 0 0 (4*n) (4*n)) := (axisRectangle_finite ..).fintype
  let A := (axisRectangle_finite 0 0 (4*n) (4*n)).toFinset
  let f := fun x => (bulkCost K L / (n:ℝ)) * shellDistance (hub n) x^(-(3/2:ℝ))
  let C := K * ((n/4:ℕ):ℝ)^(-(5/4:ℝ))
  let g := rectMajorant (4*n) (4*n) K
  have Kp := zero_lt_one.trans_le H.constant
  have Lp := zero_lt_one.trans_le L1
  have r : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have one : 0 ≤ bulkCost K L := by unfold bulkCost; positivity
  have Cp : 0 ≤ C := by unfold C; positivity
  have bound (x : Site) (hx : x ∈ axisRectangle 0 0 (4*n) (4*n)) :
      (siteLaw p).real (changeAt n x) ≤ f x + C * g x := by
    rcases le_or_gt (2*latticeDist (hub n) x) (3*n) with near|far
    · have good : 0 ≤ g x := by unfold g rectMajorant rectPivotalLocalConstant; positivity
      exact (near_price (by omega) H L1 outer near).trans (le_add_of_nonneg_right (mul_nonneg Cp good))
    have fp : 0 ≤ f x := by unfold f shellDistance; positivity
    exact (far_product np H hx far).trans (le_add_of_nonneg_left fp)
  have inside : (A:Set Site) ⊆ boxAround (hub n) (2*n) := by
    intro x hx
    have yes : x ∈ axisRectangle 0 0 (4*n) (4*n) := (Set.Finite.mem_toFinset _).mp hx
    obtain ⟨⟨a,b⟩,c,e⟩ := yes
    simp only [boxAround,mem_ofPred_eq,latticeDist,siteRadius,Prod.fst_sub,Prod.snd_sub,hub]
    omega
  have bulk : (∑ i : axisRectangle 0 0 (4*n) (4*n), f i.val) ≤
      (2*bulkCost K L * radialBudget (3/2)) * (2:ℝ)^(-(1/2:ℝ)) * (n:ℝ)^(-(1/2:ℝ)) := by
    rw [← Finset.sum_subtype A (fun x => Set.Finite.mem_toFinset _) f]
    have count := anchored_bulk_sum A (hub n) (by omega) inside f (C:=2*bulkCost K L)
      (by positivity) (fun x _ => by push_cast; unfold f; field_simp; exact le_rfl)
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ)≤2)
      (Nat.cast_nonneg n)] at count
    exact count.trans_eq (by ring)
  have wall : C * (∑ i : axisRectangle 0 0 (4*n) (4*n), g i.val) ≤
      K * (8:ℝ)^(5/4:ℝ) * rectRussoConstant K * (5:ℝ)^(3/4:ℝ) * (n:ℝ)^(-(1/2:ℝ)) := by
    have zone := rectMajorant_sum (4*n) (4*n) K
    rw [max_self] at zone
    have le : (n:ℝ)/8 ≤ ((n/4:ℕ):ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<8)]
      exact_mod_cast (show n ≤ n/4*8 by omega)
    have head := mul_le_mul_of_nonneg_left (negative_power_of_div_le r (by norm_num)
      (by norm_num : (0:ℝ)≤5/4) le) Kp.le
    have tail := Real.rpow_le_rpow (by positivity : 0 ≤ ((4*n:ℕ):ℝ)+1)
      (by exact_mod_cast (show 4*n+1≤5*n by omega) : ((4*n:ℕ):ℝ)+1 ≤ 5*(n:ℝ))
      (by norm_num : (0:ℝ)≤3/4)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 5) r.le] at tail
    have rc := rectRussoConstant_pos Kp
    apply (mul_le_mul_of_nonneg_left zone Cp).trans
    apply (mul_le_mul head (mul_le_mul_of_nonneg_left tail rc.le) (by positivity)
      (by positivity)).trans_eq
    have combine : (n:ℝ)^(-(5/4:ℝ)) * (n:ℝ)^(3/4:ℝ) = (n:ℝ)^(-(1/2:ℝ)) := by
      rw [← Real.rpow_add r]; norm_num
    rw [← combine]
    ring
  apply (Finset.sum_le_sum (fun i _ => bound i.val i.property)).trans
  rw [Finset.sum_add_distrib,jointBudget,add_mul]
  refine add_le_add bulk ?_
  rw [← Finset.mul_sum]
  exact wall

#print axioms near_price
#print axioms cost_sum
end KiwiLean.R404.Triangular.Nolin.Gates
