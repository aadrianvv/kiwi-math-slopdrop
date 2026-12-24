module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Polynomial scales for the prime-support problem. -/
@[expose] public section
namespace KiwiLean.P16a
open Filter Real Topology

/-- The assertion g(n) = n^(a+o(1)), with eventual positivity made explicit. -/
structure Growth (g : ℕ → ℕ) (a : ℝ) : Prop where
  pos : ∀ᶠ n in atTop, 0 < g n
  rate : Tendsto (fun n => log (g n) / log n) atTop (𝓝 a)

namespace Growth
variable {f g : ℕ → ℕ} {a b : ℝ}

private lemma large : ∀ᶠ n : ℕ in atTop, 1 < (n:ℝ) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop 1)

lemma const {k : ℕ} (hk : 0 < k) : Growth (fun _ => k) 0 :=
  ⟨Eventually.of_forall fun _ => hk,
   (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _⟩

lemma id : Growth (fun n => n) 1 := by
  refine ⟨eventually_gt_atTop _, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [large] with n hn
  exact (div_self (log_pos hn).ne').symm

lemma mul (hf : Growth f a) (hg : Growth g b) :
    Growth (fun n => f n * g n) (a+b) := by
  refine ⟨(hf.pos.and hg.pos).mono fun _ h => Nat.mul_pos h.1 h.2, (hf.rate.add hg.rate).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with n hn hm
  simp only [Nat.cast_mul, log_mul (by positivity : (f n:ℝ) ≠ 0) (by positivity : (g n:ℝ) ≠ 0),
    add_div]

lemma pow (hf : Growth f a) (k : ℕ) : Growth (fun n => f n ^ k) (a*k) := by
  rw [mul_comm]
  refine ⟨hf.pos.mono fun _ h => Nat.pow_pos h,
    (tendsto_const_nhds.mul hf.rate).congr' ?_⟩
  exact Eventually.of_forall fun n => by simp only [Nat.cast_pow,log_pow,mul_div_assoc]

lemma lt (hf : Growth f a) (hg : Growth g b) (h : a < b) :
    ∀ᶠ n in atTop, f n < g n := by
  filter_upwards [hf.pos,hg.pos,large,hf.rate.eventually_lt hg.rate h] with n h1 h2 hn ht
  exact Nat.cast_lt.mp ((log_lt_log_iff (by positivity : 0 < (f n:ℝ))
    (by positivity : 0 < (g n:ℝ))).mp ((div_lt_div_iff_of_pos_right (log_pos hn)).mp ht))

lemma squeeze {u v : ℕ → ℕ} (hu : Growth u a) (hv : Growth v a)
    (hl : ∀ᶠ n in atTop, u n ≤ f n) (hh : ∀ᶠ n in atTop, f n ≤ v n) : Growth f a := by
  have hp := (hu.pos.and hl).mono fun _ h => h.1.trans_le h.2
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hu.rate hv.rate ?_ ?_⟩
  · filter_upwards [hu.pos,hl] with n hn h
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (Nat.cast_le.mpr h))
      (log_natCast_nonneg n)
  · filter_upwards [hp,hh] with n hn h
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) (Nat.cast_le.mpr h))
      (log_natCast_nonneg n)

lemma maxGrowth (hf : Growth f a) (hg : Growth g b) :
    Growth (fun n => max (f n) (g n)) (max a b) := by
  refine ⟨hf.pos.mono fun _ h => h.trans_le (le_max_left ..), (hf.rate.max hg.rate).congr' ?_⟩
  filter_upwards [hf.pos,hg.pos] with n hn hm
  rcases le_total (f n) (g n) with h|h
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (Nat.cast_le.mpr h)) (log_natCast_nonneg n))]
  · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right
      (log_le_log (by positivity) (Nat.cast_le.mpr h)) (log_natCast_nonneg n))]

lemma add (hf : Growth f a) (hg : Growth g b) :
    Growth (fun n => f n + g n) (max a b) := by
  have hm := hf.maxGrowth hg
  have ht := (const (by decide : 0 < 2)).mul hm
  rw [zero_add] at ht
  exact squeeze hm ht (.of_forall fun _ => by omega) (.of_forall fun _ => by omega)

lemma floor {a : ℝ} (ha : 0 < a) : Growth (fun n : ℕ => ⌊(n:ℝ)^a⌋₊) a := by
  have hp : ∀ᶠ n : ℕ in atTop, 0 < ⌊(n:ℝ)^a⌋₊ := by
    filter_upwards [large] with n hn
    exact Nat.floor_pos.mpr (one_le_rpow hn.le ha.le)
  have hc : Tendsto (fun n : ℕ => a - log 2 / log n) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      ((tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_div_atTop (log 2))
  refine ⟨hp, tendsto_of_tendsto_of_tendsto_of_le_of_le' hc tendsto_const_nhds ?_ ?_⟩
  · filter_upwards [large,hp] with n hn hp'
    have hpos : (0:ℝ) < n := by linarith
    have hu : (n:ℝ)^a ≤ 2 * ⌊(n:ℝ)^a⌋₊ := by
      linarith only [Nat.lt_floor_add_one ((n:ℝ)^a), (Nat.one_le_cast.mpr hp' :
        (1:ℝ) ≤ ⌊(n:ℝ)^a⌋₊)]
    have hh := log_le_log (by positivity) hu
    rw [log_rpow hpos,log_mul (by norm_num) (by positivity)] at hh
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (log_pos hn)]
    linarith
  · filter_upwards [large,hp] with n hn hp'
    have hh := log_le_log (by positivity) (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^a))
    rw [log_rpow (by linarith : 0 < (n:ℝ))] at hh
    exact (div_le_iff₀ (log_pos hn)).mpr hh

end Growth
end KiwiLean.P16a
