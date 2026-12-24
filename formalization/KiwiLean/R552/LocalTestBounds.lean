import KiwiLean.R552.LocalTestSolution

/-! # Uniform low-activity bounds for the solved local test

For x d ≤ 1/6, the positive solution is between 3/4 and 1 and
each discrete slope is at least x/2. These are comparison barriers
for the two finite equations, including the boundary rows.
-/

set_option autoImplicit false

open Set Finset
noncomputable section
namespace KiwiLean.R552

private def rowEval (D : ℕ) (x : ℝ) (c f : ℕ → ℝ) (i : ℕ) : ℝ :=
  c i * f i + ((D:ℝ)-i) * (f i - f (i+1)) +
    x*i*((i:ℝ)-1) * (f i - f (i-1))

private theorem row_lower {D : ℕ} {x : ℝ} (hx : 0 ≤ x)
    {c f : ℕ → ℝ} (hc : ∀ i ≤ D, 0 < c i)
    {b : ℝ} (hb : ∀ i ≤ D, c i * b ≤ rowEval D x c f i) :
    ∀ i ≤ D, b ≤ f i := by
  intro i hi
  by_contra ht
  obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image (range (D+1)) f
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le hi)⟩
  have hjD := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hj' := (hMin i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans_lt (lt_of_not_ge ht)
  have hprev : f j - f (j-1) ≤ 0 := sub_nonpos.mpr
    (hMin _ (Finset.mem_range.mpr (by omega)))
  have hb' : 0 ≤ x*j*((j:ℝ)-1) := by
    by_cases hz : j = 0
    · simp [hz]
    · have hJ : (1:ℝ) ≤ j := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz)
      positivity
  have hNext : ((D:ℝ)-j) * (f j - f (j+1)) ≤ 0 := by
    by_cases hjz : j = D
    · simp [hjz]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hjD))
        (sub_nonpos.mpr (hMin _ (Finset.mem_range.mpr (by omega))))
  have hR : rowEval D x c f j ≤ c j * f j := by
    unfold rowEval
    linarith [mul_nonpos_of_nonneg_of_nonpos hb' hprev]
  exact (not_lt_of_ge (hb _ hjD)) (hR.trans_lt (mul_lt_mul_of_pos_left hj' (hc _ hjD)))

private theorem slope_eq_of_system {D : ℕ} {x : ℝ} {h : ℕ → ℝ}
    (hs : ∀ i ≤ D, occupancyTestOp D x h i = 1) {i : ℕ} (hi : i < D) :
    occupancySlopeOp D x (fun j => h j - h (j+1)) i = 2*x*h (i+1) := by
  have he : occupancyTestOp D x h i - occupancyTestOp D x h (i+1) =
      occupancySlopeOp D x (fun j => h j - h (j+1)) i - 2*x*h (i+1) := by
    cases i with
    | zero => simp [occupancyTestOp,occupancySlopeOp]; ring
    | succ i =>
      simp only [occupancyTestOp,occupancySlopeOp,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      ring
  rw [hs _ hi.le,hs _ (Nat.succ_le_of_lt hi),sub_self] at he
  linarith

theorem localTest_bounds (D : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxd : x*((D:ℝ)+1) ≤ 1/6)
    {h : ℕ → ℝ} (hs : ∀ i ≤ D, occupancyTestOp D x h i = 1) :
    (∀ i ≤ D, 3/4 ≤ h i ∧ h i ≤ 1) ∧ (∀ i < D, x/2 ≤ h i - h (i+1)) := by
  let c (i : ℕ) := (1:ℝ) + 2*x*i
  have hc (i : ℕ) (_ : i ≤ D) : 0 < c i := by dsimp [c]; positivity
  have he (i : ℕ) (hi : i ≤ D) : rowEval D x c h i = 1 := hs i hi
  have hbelow (i : ℕ) (hi : i ≤ D) : 3/4 ≤ h i := by
    apply row_lower hx hc (i := i) ?_ hi
    intro j hj
    rw [he _ hj]
    dsimp [c]
    have hJ : (j:ℝ) ≤ D := by exact_mod_cast hj
    linarith [mul_le_mul_of_nonneg_left hJ hx]
  have habove (i : ℕ) (hi : i ≤ D) : h i ≤ 1 := by
    have H := row_lower hx hc (f := fun i => -h i) (b := -1) (fun j hj => ?_) i hi
    · linarith
    have hEq : rowEval D x c (fun i => -h i) j = -rowEval D x c h j := by simp only [rowEval]; ring
    rw [hEq,he _ hj]
    dsimp [c]
    linarith [mul_nonneg hx (Nat.cast_nonneg (α := ℝ) j)]
  refine ⟨fun i hi => ⟨hbelow i hi,habove i hi⟩,?_⟩
  cases D with
  | zero => intro i hi; omega
  | succ D =>
    let g (i : ℕ) := h i - h (i+1)
    let c' (i : ℕ) := (2:ℝ) + 4*x*i
    have hc' (i : ℕ) (_ : i ≤ D) : 0 < c' i := by dsimp [c']; positivity
    intro i hi
    apply row_lower hx hc' (f := g) (b := x/2) ?_ i (Nat.le_of_lt_succ hi)
    intro j hj
    have he : rowEval D x c' g j = 2*x*h (j+1) := by
      have hh := slope_eq_of_system hs (show j < D+1 by omega)
      unfold rowEval occupancySlopeOp at *
      dsimp [c',g] at *
      push_cast at hh
      linarith
    rw [he]
    have hJ : (j:ℝ) ≤ D := by exact_mod_cast hj
    have H1 : c' j ≤ 8/3 := by
      dsimp [c']
      push_cast at hxd
      linarith [mul_le_mul_of_nonneg_left hJ hx]
    have H2 := hbelow (j+1) (Nat.succ_le_succ hj)
    linarith [mul_le_mul_of_nonneg_right H1 (by positivity : 0 ≤ x/2),
      mul_le_mul_of_nonneg_left H2 (by positivity : 0 ≤ 2*x)]

end KiwiLean.R552
