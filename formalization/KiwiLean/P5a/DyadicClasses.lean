module

public import KiwiLean.P5a.UpperDyadic
public import KiwiLean.P5a.ClockSeparation
public import KiwiLean.P5a.SparseGrid

/-! # The finite partition by dyadic imbalance

The mean bound on the tree gives both a cap on the number of occupied
classes and the coarse group variance input. The large-imbalance classes
are retained alongside the others. -/

@[expose] public section
namespace KiwiLean.P5a.SparseReplay
open Real Finset ClockGrid SparseGrid
open scoped BigOperators

set_option maxHeartbeats 1000000

variable {m i j : ℕ} {ρ : ℝ} {D : ClockTree}

theorem imbalance_nonneg (D : ClockTree) (a : ClockNode m) :
    0 ≤ splitImbalance D a := (abs_nonneg _).trans (le_max_left _ _)

theorem imbalance_sum (hD : ∀ l p, 0 ≤ D l p) (hmean : ∀ l, (𝔼 p, D l p) ≤ ρ)
    (m : ℕ) : (∑ p : ClockNode m, splitImbalance D p) ≤ (2:ℝ)^m * (3*ρ) := by
  have hh (p : ClockNode m) :
      splitImbalance D p ≤ D m p + 2 * childAverage (D (m+1)) p := by
    have h₀ := hD m p
    have h₁ := hD (m+1) (clockChild p false)
    have h₂ := hD (m+1) (clockChild p true)
    unfold splitImbalance childAverage
    apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith
  have hb : (𝔼 p : ClockNode m, splitImbalance D p) ≤ 3*ρ := by
    refine (expect_le_expect (s := univ) (fun p _ => hh p)).trans ?_
    rw [expect_add_distrib,← mul_expect,← mean_children]
    linarith only [hmean m,hmean (m+1)]
  rw [expect_eq_sum_div_card,card_univ,card_clockNode,Nat.cast_pow,Nat.cast_ofNat] at hb
  exact ((div_le_iff₀ (by positivity)).mp hb).trans_eq (mul_comm _ _)

theorem imbalance_power (D : ClockTree) (ρ : ℝ) (p : ClockNode m) :
    ∃ j : ℕ, (2:ℝ)^j ≤ 1 + splitImbalance D p / |ρ|^(2/3:ℝ) ∧
      1 + splitImbalance D p / |ρ|^(2/3:ℝ) < (2:ℝ)^(j+1) := by
  exact exists_nat_pow_near (le_add_of_nonneg_right
    (div_nonneg (imbalance_nonneg D p) (by positivity))) (by norm_num)

noncomputable def dyadicClass (D : ClockTree) (ρ : ℝ) (p : ClockNode m) :=
  Classical.choose (imbalance_power D ρ p)

noncomputable def group (D : ClockTree) (ρ : ℝ) (m j : ℕ) :=
  (univ : Finset (ClockNode m)).filter fun p => dyadicClass D ρ p = j

noncomputable def groupFraction (D : ClockTree) (ρ : ℝ) (m j : ℕ) :=
  (group D ρ m j).card / (2:ℝ)^m

theorem group_bounds (hρ : 0 ≤ ρ) {p : ClockNode m} (hp : p ∈ group D ρ m j) :
    (2:ℝ)^j ≤ 1 + splitImbalance D p / ρ^(2/3:ℝ) ∧
      1 + splitImbalance D p / ρ^(2/3:ℝ) < (2:ℝ)^(j+1) := by
  rw [← (mem_filter.mp hp).2]
  simpa only [abs_of_nonneg hρ,dyadicClass] using Classical.choose_spec (imbalance_power D ρ p)

theorem group_imbalance (hρ : 0 < ρ) {p : ClockNode m} (hp : p ∈ group D ρ m j) :
    splitImbalance D p ≤ 2 * (2:ℝ)^j * ρ^(2/3:ℝ) := by
  have hh := (group_bounds hρ.le hp).2
  rw [pow_succ] at hh
  exact (div_le_iff₀ (by positivity)).mp (by linarith only [hh])

theorem group_fraction_bounds (D : ClockTree) (ρ : ℝ) (m j : ℕ) :
    0 ≤ groupFraction D ρ m j ∧ groupFraction D ρ m j ≤ 1 := by
  unfold groupFraction
  refine ⟨by positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast (card_le_univ (group D ρ m j)).trans_eq (card_clockNode m)

noncomputable def groupConstant := 2 + 4 * ((3:ℝ)^(2/3:ℝ) * (2:ℝ)^(1/3:ℝ))

theorem group_size (hρ : 0 < ρ) (hD : ∀ l p, 0 ≤ D l p)
    (hmean : ∀ l, (𝔼 p, D l p) ≤ ρ) (m j : ℕ) :
    groupFraction D ρ m j ≤ groupConstant *
      (codingFactor (ρ^(1/3:ℝ)) (levelLoss ρ D) m)^(1/3:ℝ) * ((2:ℝ)^j)^(-2/3:ℝ) := by
  have hh (p) (hp : p ∈ group D ρ m j) :
      ∃ b, (2:ℝ)^j ≤ 1 + |D (m+1) (clockChild p b) - D m p| / ρ^(2/3:ℝ) := by
    have he := (group_bounds hρ.le hp).1
    unfold splitImbalance at he
    rcases le_total |D (m+1) (clockChild p true) - D m p|
      |D (m+1) (clockChild p false) - D m p| with h | h
    · exact ⟨false,by rwa [max_eq_left h] at he⟩
    · exact ⟨true,by rwa [max_eq_right h] at he⟩
  simpa only [groupFraction,groupConstant,card_clockNode,Nat.cast_pow,Nat.cast_ofNat] using
    imbalance_group_size hρ hD hmean (by positivity : 0 < (2:ℝ)^j) hh

theorem group_mass (hρ : 1 ≤ ρ) (hD : ∀ l p, 0 ≤ D l p)
    (hmean : ∀ l, (𝔼 p, D l p) ≤ ρ) (m j : ℕ) :
    (2:ℝ)^j * groupFraction D ρ m j * ρ^(2/3:ℝ) ≤ 4*ρ := by
  let R := ρ^(2/3:ℝ)
  let N := (2:ℝ)^m
  let T := group D ρ m j
  have hR : 0 < R := rpow_pos_of_pos (zero_lt_one.trans_le hρ) _
  have hr : R ≤ ρ := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hρ (by norm_num : (2/3:ℝ) ≤ 1)
  have hn : 0 < N := by unfold N; positivity
  have hp (p) (hp : p ∈ T) : (2:ℝ)^j * R ≤ R + splitImbalance D p := by
    have h := mul_le_mul_of_nonneg_right (group_bounds (zero_le_one.trans hρ) hp).1 hR.le
    change (2:ℝ)^j * R ≤ (1 + splitImbalance D p / R) * R at h
    rwa [add_mul,one_mul,div_mul_cancel₀ _ hR.ne'] at h
  have hs := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have ht := (sum_le_sum_of_subset_of_nonneg (f := fun p => splitImbalance D p) (subset_univ T)
    (fun p _ _ => imbalance_nonneg D p)).trans (imbalance_sum hD hmean m)
  have hc : (T.card:ℝ) ≤ N := by
    unfold N
    exact_mod_cast (card_le_univ T).trans_eq (card_clockNode m)
  have h₁ := mul_le_mul hc hr hR.le hn.le
  change (2:ℝ)^j * ((T.card:ℝ)/N) * R ≤ 4*ρ
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hn]
  change (∑ p ∈ T, splitImbalance D p) ≤ N*(3*ρ) at ht
  linarith only [hs,h₁,ht]

theorem group_all (hD : ∀ l p, 0 ≤ D l p) (hmean : ∀ l, (𝔼 p, D l p) ≤ (2:ℝ)^i)
    (f : ClockNode m → ℝ) :
    (∑ p, f p) = ∑ j ∈ range (m+i+3), ∑ p ∈ group D ((2:ℝ)^i) m j, f p := by
  let ρ := (2:ℝ)^i
  have hρ : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hR := one_le_rpow hρ (by norm_num : (0:ℝ) ≤ 2/3)
  have hmap (p : ClockNode m) (_ : p ∈ univ) :
      dyadicClass D ρ p ∈ range (m+i+3) := by
    have hu := (single_le_sum (s := univ) (f := fun q : ClockNode m => splitImbalance D q)
      (fun q _ => imbalance_nonneg D q) (mem_univ p)).trans (imbalance_sum hD hmean m)
    have hh := (group_bounds (zero_le_one.trans hρ) (show p ∈ group D ρ m (dyadicClass D ρ p) by
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩)).1
    have hb := div_le_self (imbalance_nonneg D p) hR
    have hc : 1 ≤ (2:ℝ)^m * (2:ℝ)^i := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hρ
    apply mem_range.mpr
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add,pow_add]
    linarith only [hu,hh,hb,hc]
  exact (sum_fiberwise_of_maps_to hmap f).symm

end KiwiLean.P5a.SparseReplay
