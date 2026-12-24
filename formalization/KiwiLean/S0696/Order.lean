import KiwiLean.S0696.Density

@[expose] public section

namespace KiwiLean.S0696

noncomputable section

local instance orderNeZero (D : ℕ) : NeZero (2 * D + 1) := ⟨by omega⟩

local instance orderLayerTagFintype : Fintype LayerTag where
  elems := {.A, .B, .D}
  complete := by
    intro x
    cases x <;> simp

local instance orderCoordWithSumFintype (D : ℕ) (s : ZMod (2 * D + 1)) :
    Fintype (coordWithSum D (2 * D + 1) s) := by
  classical
  exact Fintype.ofFinite _

local instance orderVertexFintype (D : ℕ) : Fintype (Vertex D (2 * D + 1)) :=
  Fintype.ofEquiv _ (vertexEquiv D (2 * D + 1)).symm

def s0696N (D : ℕ) : ℕ := 3 * (2 * D + 1) ^ (D - 1)

lemma card_s0696Graph_eq_s0696N (D : ℕ) (hD : 3 ≤ D) :
    Fintype.card (Vertex D (2 * D + 1)) = s0696N D := by
  rw [card_s0696Graph_vertex D hD]
  rfl

lemma lt_s0696N_self (n : ℕ) (hn : 1 ≤ n) : n < s0696N n := by
  by_cases h : n = 1
  · subst n
    norm_num [s0696N]
  have hn2 : 2 ≤ n := by omega
  have hpow : 2 * n + 1 ≤ (2 * n + 1) ^ (n - 1) := Nat.le_pow (by omega)
  have hmul := Nat.mul_le_mul_left 3 hpow
  dsimp [s0696N]
  omega

lemma exists_s0696N_interval {n D₀ : ℕ} (hD₀ : 4 ≤ D₀) (hn : s0696N D₀ ≤ n) :
    ∃ d : ℕ, D₀ ≤ d ∧ s0696N d ≤ n ∧ n < s0696N (d + 1) := by
  classical
  let P : ℕ → Prop := fun d => s0696N d ≤ n
  let d : ℕ := Nat.findGreatest P (n + 1)
  have hP0 : P 0 := by
    have h3 : 3 ≤ n := by
      have hself : D₀ < s0696N D₀ := lt_s0696N_self D₀ (by omega)
      have hDn : D₀ < n := hself.trans_le hn
      omega
    change s0696N 0 ≤ n
    rw [show s0696N 0 = 3 by norm_num [s0696N]]
    exact h3
  have hdP : P d := Nat.findGreatest_spec (Nat.zero_le (n + 1)) hP0
  have hd4 : D₀ ≤ d := by
    have hself : D₀ < s0696N D₀ := lt_s0696N_self D₀ (by omega)
    have hbound : D₀ ≤ n + 1 := by omega
    apply Nat.le_findGreatest (P := P) hbound
    exact hn
  have hd_le : d ≤ n := by
    have hd_bound : d ≤ n + 1 := Nat.findGreatest_le _
    by_contra h
    have heq : d = n + 1 := by omega
    rw [heq] at hdP
    have hself := lt_s0696N_self (n + 1) (by omega)
    dsimp [P] at hdP
    omega
  have hnext : ¬P (d + 1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self d) (by omega)
  exact ⟨d, hd4, hdP, by dsimp [P] at hnext; omega⟩

lemma nine_mul_le_s0696N (D : ℕ) (hD : 4 ≤ D) : 9 * D ≤ s0696N D := by
  have hpow : (2 * D + 1) ^ 2 ≤ (2 * D + 1) ^ (D - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmul := Nat.mul_le_mul_left 3 hpow
  dsimp [s0696N]
  nlinarith

lemma sixteen_le_s0696N (D : ℕ) (hD : 4 ≤ D) : 16 ≤ s0696N D := by
  have hpow : (2 * D + 1) ^ 2 ≤ (2 * D + 1) ^ (D - 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hmul := Nat.mul_le_mul_left 3 hpow
  dsimp [s0696N]
  nlinarith

lemma s0696N_ratio_real (D : ℕ) (hD : 4 ≤ D) :
    (s0696N (D + 1) : ℝ) ≤ 9 * (D : ℝ) * (s0696N D : ℝ) := by
  have hDreal : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  let A : ℝ := 2 * (D : ℝ) + 1
  let B : ℝ := 2 * (D : ℝ) + 3
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB : B / A = 1 + 2 / A := by
    dsimp [A, B]
    field_simp
    ring
  have hDA : (D : ℝ) * (2 / A) ≤ 1 := by
    rw [show (D : ℝ) * (2 / A) = (2 * (D : ℝ)) / A by ring]
    apply (div_le_one hA).mpr
    dsimp [A]
    linarith
  have hexp : (B / A) ^ D ≤ 3 := by
    calc
      (B / A) ^ D = (1 + 2 / A) ^ D := by rw [hAB]
      _ ≤ (Real.exp (2 / A)) ^ D :=
        pow_le_pow_left₀ (by positivity)
          (by simpa [add_comm] using Real.add_one_le_exp (2 / A)) _
      _ = Real.exp ((D : ℝ) * (2 / A)) := by rw [Real.exp_nat_mul]
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hDA
      _ ≤ 3 := Real.exp_one_lt_three.le
  have hApow : A ^ D = A ^ (D - 1) * A := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega]
    rw [pow_succ]
  have hBpow : B ^ D = A ^ (D - 1) * A * (B / A) ^ D := by
    rw [div_pow]
    field_simp [hA.ne']
    rw [hApow]
    ring
  have hA3 : 3 * A ≤ 9 * (D : ℝ) := by
    dsimp [A]
    linarith
  simp only [s0696N, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * ((D : ℝ) + 1) + 1 = B by dsimp [B]; ring]
  change 3 * B ^ D ≤ 9 * (D : ℝ) * (3 * A ^ (D - 1))
  rw [hBpow]
  calc
    3 * (A ^ (D - 1) * A * (B / A) ^ D) ≤ 3 * (A ^ (D - 1) * A * 3) := by
      gcongr
    _ = (3 * A) * (3 * A ^ (D - 1)) := by ring
    _ ≤ (9 * (D : ℝ)) * (3 * A ^ (D - 1)) :=
      mul_le_mul_of_nonneg_right hA3 (by positivity)

lemma s0696N_ratio (D : ℕ) (hD : 4 ≤ D) :
    s0696N (D + 1) ≤ 9 * D * s0696N D := by
  exact_mod_cast s0696N_ratio_real D hD

end

end KiwiLean.S0696
