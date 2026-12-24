module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-! The parametrized branches of the minimum-entropy profile. -/
@[expose] public section
namespace KiwiLean.P6a.Scalar
open Set Real
noncomputable section

/-- Collision probability of k equal masses and one smaller mass. -/
def X (k t : ℝ) := (k + t^2) / (k + t)^2

/-- Shannon entropy of the same law, with `Real.log 0 = 0`. -/
def H (k t : ℝ) := log (k + t) - t * log t / (k + t)

/-- Equation (1) on every branch, including both endpoints. -/
def Profile (h : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ t ∈ Icc (0 : ℝ) 1, h (X k t) = H k t

variable {k t u x y : ℝ}

@[simp] lemma X_zero (k : ℝ) : X k 0 = 1/k := by
  by_cases hk : k = 0
  · simp [X, hk]
  simp only [X, sq, zero_mul, add_zero]
  field_simp

@[simp] lemma X_one (k : ℝ) : X k 1 = 1/(k+1) := by
  simp only [X, sq, one_mul]
  by_cases hk : k+1 = 0
  · rw [hk]; norm_num
  field_simp

@[simp] lemma H_zero (k : ℝ) : H k 0 = log k := by simp [H]
@[simp] lemma H_one (k : ℝ) : H k 1 = log (k+1) := by simp [H]

lemma X_anti (hk : 0 < k) : StrictAntiOn (X k) (Icc 0 1) := by
  intro u hu t ht hut
  have hu0 := hu.1
  have ht0 := ht.1
  have h : 0 < k*(t-u)*((k+u)*(1-t)+(k+t)*(1-u)) :=
    mul_pos (mul_pos hk (sub_pos.mpr hut))
      (add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2))
        (mul_pos (by positivity) (sub_pos.mpr (hut.trans_le ht.2))))
  rw [X, X, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

lemma X_mem (hk : 0 < k) (ht : t ∈ Icc (0 : ℝ) 1) :
    X k t ∈ Icc (1/(k+1)) (1/k) := by
  rw [← X_one, ← X_zero]
  have ha := (X_anti hk).antitoneOn
  exact ⟨ha ht (right_mem_Icc.mpr zero_le_one) ht.2, ha (left_mem_Icc.mpr zero_le_one) ht ht.1⟩

lemma X_cont (hk : 0 < k) : ContinuousOn (X k) (Icc 0 1) := by
  exact (continuousOn_const.add (continuousOn_id.pow 2)).div
    ((continuousOn_const.add continuousOn_id).pow 2)
    (fun t ht => pow_ne_zero _ (add_pos_of_pos_of_nonneg hk ht.1).ne')

lemma param (hk : 0 < k) (hx : x ∈ Icc (1/(k+1)) (1/k)) :
    ∃ t ∈ Icc (0 : ℝ) 1, X k t = x :=
  intermediate_value_Icc' zero_le_one (X_cont hk) (by simpa using hx)

lemma branch (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃ k : ℕ, 1 ≤ k ∧ x ∈ Icc (1/((k:ℝ)+1)) (1/k) := by
  let k := ⌊1/x⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hx.1, one_mul]; exact hx.2)
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  exact ⟨k, hk, (one_div_le (by positivity) hx.1).mpr (Nat.lt_floor_add_one _).le,
    (le_one_div hx.1 hk').mpr (Nat.floor_le (one_div_nonneg.mpr hx.1.le))⟩

private lemma join {a b : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (he : X a t = X b u) : H a t = H b u := by
  have ha' : 0 < (a : ℝ) := Nat.cast_pos.mpr ha
  have hb' : 0 < (b : ℝ) := Nat.cast_pos.mpr (ha.trans hab.le)
  have hc : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
  have h₁ := (X_mem ha' ht).1
  have h₂ := (X_mem hb' hu).2
  have h₃ := one_div_le_one_div_of_le (by positivity) hc
  have ht1 : t = 1 := (X_anti ha').injOn ht (right_mem_Icc.mpr zero_le_one)
    (by rw [X_one]; linarith only [h₁, h₂, h₃, he])
  have hu0 : u = 0 := (X_anti hb').injOn hu (left_mem_Icc.mpr zero_le_one)
    (by rw [X_zero]; linarith only [h₁, h₂, h₃, he])
  rw [ht1, hu0, X_one, X_zero, one_div, one_div, inv_inj] at he
  rw [ht1, hu0, H_one, H_zero, he]

private lemma compatible {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (he : X a t = X b u) : H a t = H b u := by
  rcases lt_trichotomy a b with h | rfl | h
  · exact join ha h ht hu he
  · exact congrArg _ ((X_anti (Nat.cast_pos.mpr ha)).injOn ht hu he)
  · exact (join hb h hu ht he.symm).symm

/-- The branch formula is consistent at reciprocal integers. -/
theorem exists_profile : ∃ h : ℝ → ℝ, Profile h := by
  classical
  let R (x y : ℝ) := ∃ k : ℕ, 1 ≤ k ∧ ∃ t ∈ Icc (0 : ℝ) 1, X k t = x ∧ H k t = y
  refine ⟨fun x => if e : ∃ y, R x y then e.choose else 0, ?_⟩
  intro a ha t ht
  have e : ∃ y, R (X a t) y := ⟨_, a, ha, t, ht, rfl, rfl⟩
  dsimp only
  rw [dite_eq_left e]
  obtain ⟨b, hb, u, hu, he, hv⟩ := e.choose_spec
  exact hv.symm.trans (compatible hb ha hu ht he)

/-- Piecewise antitonicity on all branches up to a cutoff b. -/
lemma glue {f : ℝ → ℝ} {b : ℝ}
    (loc : ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      u ≤ t → X k u < b → f (X k u) ≤ f (X k t))
    (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) (hb : y < b) : f y ≤ f x := by
  obtain ⟨k, hk, hl, hr⟩ := branch ⟨hx, hxy.trans hy⟩
  have aux (n : ℕ) (hn : 1 ≤ n) (p q : ℝ) (hp : 1/((n:ℝ)+1) ≤ p)
      (hpq : p ≤ q) (hq : q ≤ 1/(n:ℝ)) (hqb : q < b) : f q ≤ f p := by
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨t, ht, rfl⟩ := param hn' ⟨hp, hpq.trans hq⟩
    obtain ⟨u, hu, rfl⟩ := param hn' ⟨hp.trans hpq, hq⟩
    exact loc n hn u hu t ht (le_of_not_gt (fun h => hpq.not_gt (X_anti hn' ht hu h))) hqb
  clear hx
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt y (1 / ((k+1 : ℕ) : ℝ)) with h | h
    · exact aux _ hk x y hl hxy h hb
    have hk' : 1 ≤ k := by
      by_contra! hz
      have he : k = 0 := by omega
      simp [he] at h
      linarith
    have h₁ := aux _ hk x _ hl hr le_rfl (h.trans hb)
    refine le_trans (ih ?_ hk' ?_ ?_) h₁
    · exact h.le
    · simp
    · simp only [Nat.cast_add, Nat.cast_one]
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hk') (by linarith)

end
end KiwiLean.P6a.Scalar
