import KiwiLean.R007.MiddleJoin

/-! # Iterated comparison price using a common cut at the end of each dyadic block -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ} {M K R S : ℝ}

def price (hM : 0 < M) (m : ℕ) (K R : ℝ) :=
  let μ := pairLaw (boltzTilt M hM) m
  (μ.prod μ).real (lead M K R m)

theorem monotone_price (hM : 0 < M) (m : ℕ) (K : ℝ) (hr : R ≤ S) :
    price hM m K R ≤ price hM m K S :=
  measureReal_mono (fun _ hx => ⟨hx.1,hx.2.1.trans hr,hx.2.2.trans hr⟩)

theorem seed (n m : ℕ) (hm : 0 < m) (R x : ℝ) :
    startPrice n m R x ^ 2 ≤ price (temperature_pos n) m 0 (2*R*√(m:ℝ)) := by
  let μ := pairLaw (originalTilt n) m
  let A := starts n m R x
  have hh : μ.real A^2 = (μ.prod μ).real
      {z : ArrayPair m × ArrayPair m | Twin.success A z.1 z.2} := by
    rw [real_sections]
    exact (Twin.crossed_price _ A).symm
  have hs {u v : Fin m → ℕ} (h : (v,u) ∈ A) (k : ℕ) :
      0 ≤ effect (temperature n) 0 u k - effect (temperature n) 0 v k := by
    have hu := h.1.1 (min k m) (min_le_right ..)
    have he (z : Fin m → ℕ) : cappedMass (min k m) z = cappedMass k z := by
      apply sum_congr rfl
      intro i _
      rw [min_assoc,min_eq_right (show i.val+1 ≤ m from i.isLt)]
    rw [effect_cap (temperature_pos n)]
    apply div_nonneg _ (temperature_pos n).le
    rw [raw,he,he] at hu
    exact (Nat.cast_nonneg _).trans hu
  apply hh.le.trans
  refine measureReal_mono ?_
  intro z hz
  refine ⟨fun k => ?_,net_typical (temperature_pos n) hm ⟨hz.1.2.2,hz.2.2.1⟩,
    net_typical (temperature_pos n) hm ⟨hz.1.2.1,hz.2.2.2⟩⟩
  rw [zero_mul,mul_zero]
  exact ⟨hs hz.1 k,hs hz.2 k⟩

theorem join_law (q : Tilt) (m : ℕ) :
    let μ := pairLaw q m
    let ν := tailPairLaw q m m
    let omegaLaw := pairLaw q (m+m)
    MeasurePreserving (fun z => join z.1 z.2) ((μ.prod μ).prod (ν.prod ν)) (omegaLaw.prod omegaLaw) := by
  intro μ ν omegaLaw
  have hs : MeasurePreserving Prod.swap ν ν := Measure.measurePreserving_swap
  have hp := (MeasurePreserving.id (μ.prod μ)).prod ((MeasurePreserving.id ν).prod hs)
  have he := append_wing_pair_law q m m
  exact (he.prod he).comp ((regroup_law μ μ ν ν).comp hp)

theorem next_price (hM : 0 < M) (hm : 0 < m) (hm' : (2:ℝ)*m ≤ M)
    (hk : 0 ≤ K) (hc : ceiling K ≤ √(m:ℝ)) (R : ℝ) :
    price hM m 0 R * exp (-(2*fee K)) ≤
      price hM (m+m) K (R+tolerance*√(m:ℝ)) := by
  let q := boltzTilt M hM
  let A := lead M 0 R m
  let B := favorable M K m
  let μ := pairLaw q m
  let ν := tailPairLaw q m m
  have he : exp (-(2*fee K)) ≤ ν.real B * ν.real B := by
    rw [two_mul,neg_add,exp_add]
    exact mul_self_le_mul_self (exp_pos _).le (favorable_price hM hm hm' hk hc)
  let omegaLaw := pairLaw q (m+m)
  change (μ.prod μ).real A * _ ≤ (omegaLaw.prod omegaLaw).real _
  apply (mul_le_mul_of_nonneg_left he measureReal_nonneg).trans
  rw [←measureReal_prod_prod,←measureReal_prod_prod]
  conv_rhs =>
    rw [measureReal_def,←(join_law q m).measure_preimage
      (Set.to_countable _).measurableSet.nullMeasurableSet,←measureReal_def]
  exact measureReal_mono (fun _ hz => join_lead hm hk le_rfl hz.1 hz.2)

def reach (m j : ℕ) := m*2^j
theorem reach_pos (hm : 0 < m) (j : ℕ) : 0 < reach m j := by unfold reach; positivity
theorem reach_ge (_hm : 0 < m) (j : ℕ) : m ≤ reach m j := Nat.le_mul_of_pos_right _ (by positivity)
theorem reach_step (m j : ℕ) : reach m (j+1) = reach m j + reach m j := by
  unfold reach
  rw [pow_succ,←mul_assoc,mul_two]

theorem budget_next (R : ℝ) (m : ℕ) :
    R + 3*tolerance*√(m:ℝ)+tolerance*√(m:ℝ) ≤
      R + 3*tolerance*√(((m+m:ℕ):ℝ)) := by
  have hs : 4*√(m:ℝ) ≤ 3*√(((m+m:ℕ):ℝ)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _),Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  linarith only [mul_le_mul_of_nonneg_left hs tolerance_pos.le]

theorem extend_price (hM : 0 < M) (hm : 0 < m) (hc : ceiling 0 ≤ √(m:ℝ))
    (R : ℝ) (j : ℕ) (hf : (reach m j:ℝ) ≤ M) :
    price hM m 0 R * exp (-(2*fee 0*j)) ≤
      price hM (reach m j) 0 (R+3*tolerance*√(reach m j:ℝ)) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,neg_zero,exp_zero,mul_one,reach,pow_zero]
    exact monotone_price _ _ _ (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) tolerance_pos.le) (sqrt_nonneg _)))
  | succ j ih =>
    rw [reach_step,Nat.cast_add] at hf
    have hp := reach_pos hm j
    have ht := next_price hM hp (by linarith : (2:ℝ)*reach m j ≤ M) le_rfl
      (hc.trans (sqrt_le_sqrt (Nat.cast_le.mpr (reach_ge hm j)))) (R+3*tolerance*√(reach m j:ℝ))
    rw [Nat.cast_succ,mul_add,mul_one,neg_add,exp_add,←mul_assoc,reach_step]
    apply (mul_le_mul_of_nonneg_right (ih (by linarith [Nat.cast_nonneg (α:=ℝ) (reach m j)]))
      (exp_pos _).le).trans
    exact ht.trans (monotone_price _ _ _ (budget_next _ _))

#print axioms extend_price
end KiwiLean.R007.Switch.Low.Middle
