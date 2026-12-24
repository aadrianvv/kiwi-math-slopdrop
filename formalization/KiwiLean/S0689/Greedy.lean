module

public import KiwiLean.S0689.PartialSums

@[expose] public section

namespace KiwiLean.S0689.Weighted

noncomputable section

open Filter

def greedyRound (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

theorem abs_sub_greedyRound_le (x : ℝ) : |x - (greedyRound x : ℝ)| ≤ 1 / 2 := by
  have hlo : (greedyRound x : ℝ) ≤ x + 1 / 2 := by
    exact Int.floor_le _
  have hhi : x + 1 / 2 < (greedyRound x : ℝ) + 1 := by
    exact Int.lt_floor_add_one _
  rw [abs_le]
  constructor <;> linarith

theorem abs_sub_greedyRound_mul_le {x p : ℝ} (hp : 0 < p) :
    |x - (greedyRound (x / p) : ℝ) * p| ≤ p / 2 := by
  have h := abs_sub_greedyRound_le (x / p)
  have heq : (x / p - (greedyRound (x / p) : ℝ)) * p =
      x - (greedyRound (x / p) : ℝ) * p := by
    field_simp
  calc
    |x - (greedyRound (x / p) : ℝ) * p| =
        |(x / p - (greedyRound (x / p) : ℝ)) * p| := by rw [heq]
    _ = |x / p - (greedyRound (x / p) : ℝ)| * |p| := abs_mul _ _
    _ = |x / p - (greedyRound (x / p) : ℝ)| * p := by rw [abs_of_pos hp]
    _ ≤ (1 / 2) * p := mul_le_mul_of_nonneg_right h hp.le
    _ = p / 2 := by ring

theorem greedyRound_eq_zero_of_abs_lt {x : ℝ} (hx : |x| < 1 / 2) :
    greedyRound x = 0 := by
  rw [greedyRound, Int.floor_eq_zero_iff]
  have h := abs_lt.mp hx
  constructor <;> linarith

theorem greedyRound_eq_zero_of_two_mul_abs_lt {m : ℤ} {q : ℝ}
    (hq : 0 < q) (h : 2 * |(m : ℝ)| < q) :
    greedyRound ((m : ℝ) / q) = 0 := by
  apply greedyRound_eq_zero_of_abs_lt
  rw [abs_div, abs_of_pos hq]
  apply (div_lt_iff₀ hq).mpr
  nlinarith

noncomputable def greedyUpTo (p : ℕ → ℤ) (m : ℤ) : ℕ → (ℕ →₀ ℤ)
  | 0 => Finsupp.single 0 m
  | n + 1 =>
      let k := greedyRound ((m : ℝ) / (p (n + 1) : ℝ))
      Finsupp.single (n + 1) k + greedyUpTo p (m - k * p (n + 1)) n

theorem weightedSum_greedyUpTo {p : ℕ → ℤ} (hp0 : p 0 = 1) (m : ℤ) (n : ℕ) :
    General.weightedSum p (greedyUpTo p m n) = m := by
  induction n generalizing m with
  | zero => exact General.weightedSum_single_zero hp0 m
  | succ n ih =>
      rw [greedyUpTo, General.weightedSum_add]
      have hsingle : General.weightedSum p
          (Finsupp.single (n + 1) (greedyRound ((m : ℝ) / (p (n + 1) : ℝ)))) =
          greedyRound ((m : ℝ) / (p (n + 1) : ℝ)) * p (n + 1) := by
        simp [General.weightedSum]
      rw [hsingle, ih]
      ring

theorem support_greedyUpTo_subset (p : ℕ → ℤ) (m : ℤ) (n : ℕ) :
    (greedyUpTo p m n).support ⊆ Finset.range (n + 1) := by
  classical
  induction n generalizing m with
  | zero =>
      intro i hi
      have h := Finsupp.support_single_subset hi
      simp only [Finset.mem_singleton] at h
      simp [h]
  | succ n ih =>
      rw [greedyUpTo]
      intro i hi
      have h := Finsupp.support_add hi
      rw [Finset.mem_union] at h
      rcases h with h | h
      · have h' := Finsupp.support_single_subset h
        simp only [Finset.mem_singleton] at h'
        simp [h']
      · have h' := ih _ h
        rw [Finset.mem_range] at h' ⊢
        omega

theorem greedyUpTo_succ_eq_of_threshold {p : ℕ → ℤ} {m : ℤ} {n : ℕ}
    (hp : 0 < (p (n + 1) : ℝ)) (h : 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) :
    greedyUpTo p m (n + 1) = greedyUpTo p m n := by
  rw [greedyUpTo]
  have hk : greedyRound ((m : ℝ) / (p (n + 1) : ℝ)) = 0 :=
    greedyRound_eq_zero_of_two_mul_abs_lt hp h
  rw [hk]
  simp

theorem greedyUpTo_eq_of_threshold {p : ℕ → ℤ} (hp : StrictMono p)
    {m : ℤ} {n N : ℕ} (hnN : n ≤ N) (hp0 : 0 < (p (n + 1) : ℝ))
    (h : 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) :
    greedyUpTo p m N = greedyUpTo p m n := by
  induction N, hnN using Nat.le_induction with
  | base => rfl
  | succ N hnN ih =>
      have hle : p (n + 1) ≤ p (N + 1) := hp.monotone (by omega)
      have hleR : (p (n + 1) : ℝ) ≤ (p (N + 1) : ℝ) := by exact_mod_cast hle
      have hpR : 0 < (p (N + 1) : ℝ) := hp0.trans_le hleR
      rw [greedyUpTo_succ_eq_of_threshold hpR (h.trans_le hleR)]
      exact ih

noncomputable def greedyExpansion (p : ℕ → ℤ) (m : ℤ)
    (hex : ∃ n : ℕ, 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) : ℕ →₀ ℤ := by
  classical
  exact greedyUpTo p m (Nat.find hex)

theorem weightedSum_greedyExpansion {p : ℕ → ℤ} (hp0 : p 0 = 1) (m : ℤ)
    (hex : ∃ n : ℕ, 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) :
    General.weightedSum p (greedyExpansion p m hex) = m := by
  exact weightedSum_greedyUpTo hp0 m (Nat.find hex)

theorem greedyUpTo_eq_greedyExpansion {p : ℕ → ℤ} (hp : StrictMono p)
    {m : ℤ} {hex : ∃ n : ℕ, 2 * |(m : ℝ)| < (p (n + 1) : ℝ)} {N : ℕ}
    (hN : Nat.find hex ≤ N) :
    greedyUpTo p m N = greedyExpansion p m hex := by
  have hspec := Nat.find_spec hex
  have hp0 : 0 < (p (Nat.find hex + 1) : ℝ) :=
    (show 0 ≤ 2 * |(m : ℝ)| by positivity).trans_lt hspec
  exact greedyUpTo_eq_of_threshold hp hN hp0 hspec

theorem greedyExpansion_eq_greedyUpTo_of_threshold {p : ℕ → ℤ} (hp : StrictMono p)
    {m : ℤ} {hex : ∃ n : ℕ, 2 * |(m : ℝ)| < (p (n + 1) : ℝ)} {n : ℕ}
    (hn : 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) :
    greedyExpansion p m hex = greedyUpTo p m n := by
  exact (greedyUpTo_eq_greedyExpansion hp (Nat.find_min' hex hn)).symm

theorem exists_two_mul_abs_lt_generator {p : ℕ → ℤ} (hp0 : p 0 = 1)
    (hp : StrictMono p) (m : ℤ) :
    ∃ n : ℕ, 2 * |(m : ℝ)| < (p (n + 1) : ℝ) := by
  have htop := tendsto_cast_of_strictMono_int hp0 hp
  have h : Tendsto (fun n ↦ (p (n + 1) : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n ↦ (p n : ℝ)) _ htop
    intro n
    exact_mod_cast hp.monotone (Nat.le_succ n)
  exact (h.eventually_gt_atTop (2 * |(m : ℝ)|)).exists

noncomputable def strictGreedyExpansion (p : ℕ → ℤ) (hp0 : p 0 = 1)
    (hp : StrictMono p) (m : ℤ) : ℕ →₀ ℤ :=
  greedyExpansion p m (exists_two_mul_abs_lt_generator hp0 hp m)

theorem weightedSum_strictGreedyExpansion {p : ℕ → ℤ} (hp0 : p 0 = 1)
    (hp : StrictMono p) (m : ℤ) :
    General.weightedSum p (strictGreedyExpansion p hp0 hp m) = m := by
  exact weightedSum_greedyExpansion hp0 m (exists_two_mul_abs_lt_generator hp0 hp m)

theorem strictGreedyExpansion_eq_greedyUpTo_of_threshold {p : ℕ → ℤ}
    (hp0 : p 0 = 1) (hp : StrictMono p) {m : ℤ} {n : ℕ}
    (hn : 2 * |(m : ℝ)| < (p (n + 1) : ℝ)) :
    strictGreedyExpansion p hp0 hp m = greedyUpTo p m n := by
  exact greedyExpansion_eq_greedyUpTo_of_threshold hp hn

theorem greedyRound_eq_of_abs_remainder_lt {k : ℤ} {R q : ℝ}
    (hq : 0 < q) (hR : |R| < q / 2) :
    greedyRound (((k : ℝ) * q + R) / q) = k := by
  have h := abs_lt.mp hR
  have hlower : -(1 / 2) < R / q := by
    apply (lt_div_iff₀ hq).mpr
    nlinarith
  have hupper : R / q < 1 / 2 := by
    apply (div_lt_iff₀ hq).mpr
    nlinarith
  have heq : ((k : ℝ) * q + R) / q = (k : ℝ) + R / q := by
    field_simp
  rw [greedyRound, heq, Int.floor_eq_iff]
  constructor <;> linarith

theorem greedyUpTo_succ_eq_single_add_of_remainder {p : ℕ → ℤ} {m R : ℤ}
    {k : ℤ} {n : ℕ} (hp : 0 < (p (n + 1) : ℝ))
    (hm : m = k * p (n + 1) + R) (hR : |(R : ℝ)| < (p (n + 1) : ℝ) / 2) :
    greedyUpTo p m (n + 1) =
      Finsupp.single (n + 1) k + greedyUpTo p R n := by
  rw [greedyUpTo]
  have hround : greedyRound ((m : ℝ) / (p (n + 1) : ℝ)) = k := by
    rw [hm]
    push_cast
    exact greedyRound_eq_of_abs_remainder_lt hp hR
  have hrem : m - k * p (n + 1) = R := by
    rw [hm]
    ring
  rw [hround, hrem]

def GreedyRecovery (p : ℕ → ℤ) (m : ℤ) (c : ℕ →₀ ℤ) : ℕ → Prop
  | 0 => c = Finsupp.single 0 m
  | n + 1 => ∃ k R : ℤ, ∃ d : ℕ →₀ ℤ,
      m = k * p (n + 1) + R ∧ |(R : ℝ)| < (p (n + 1) : ℝ) / 2 ∧
      c = Finsupp.single (n + 1) k + d ∧ GreedyRecovery p R d n

theorem greedyUpTo_eq_of_greedyRecovery {p : ℕ → ℤ} {m : ℤ} {c : ℕ →₀ ℤ} {n : ℕ}
    (h : GreedyRecovery p m c n) : greedyUpTo p m n = c := by
  induction n generalizing m c with
  | zero =>
      rw [greedyUpTo]
      exact h.symm
  | succ n ih =>
      rcases h with ⟨k, R, d, hm, hR, rfl, hrec⟩
      have hp : 0 < (p (n + 1) : ℝ) := by
        have hnonneg := abs_nonneg (R : ℝ)
        linarith
      rw [greedyUpTo_succ_eq_single_add_of_remainder hp hm hR, ih hrec]

end

end KiwiLean.S0689.Weighted
