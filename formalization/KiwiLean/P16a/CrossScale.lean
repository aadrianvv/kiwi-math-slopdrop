module

public import KiwiLean.P16a.TiltedCoverBasic
public import Mathlib.NumberTheory.Chebyshev

/-! Prime and reservoir counts at the cubic crossover. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Real Tilted
open scoped Nat.Prime

private theorem cross_count :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, log n/20 ≤ y →
      (π ⌊exp y⌋₊:ℝ) * log n ≤ 100 * exp y := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (tendsto_exp_atTop.eventually
    (Chebyshev.eventually_primeCounting_le zero_lt_one))
  have hl : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop (20*b),hl.eventually_ge_atTop 20]
    with n hn hn' y hy
  have hc := hb y (by linarith)
  rw [log_exp,le_div_iff₀ (by linarith)] at hc
  linarith only [hc,exp_pos y,mul_le_mul_of_nonneg_left hy
    (Nat.cast_nonneg (α := ℝ) (π ⌊exp y⌋₊)),
    mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)) (exp_pos y).le]

private theorem cross_shift {y z c : ℝ} (h : y+100 ≤ z) (hc : c ≤ 10^25) :
    c * exp y ≤ exp z := by
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (by linarith only [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) 100
  rw [← exp_nat_mul] at hp
  norm_num at hp
  have hh : c ≤ exp 100 := by linarith
  exact (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
    ((exp_add _ _).symm.trans_le (exp_le_exp.mpr (by linarith)))

private theorem cross_reserve {L D d : ℝ} {t : ℕ}
    (hl : 0 < L) (hd : 10^8 ≤ D) (hd' : D ≤ 0.18*L)
    (ht : (t:ℝ)*L = exp (L/3+D))
    (hlo : L/3-1.25*D ≤ d) (hhi : d ≤ L/3-D) :
    let M := reserve d
    0 < M ∧ 10^10 * exp d ≤ (M:ℝ)*L ∧ 10^11*M ≤ t ∧ log (2+(t:ℝ)/M) ≤ 10*D := by
  intro M
  have hd₁ : 0 < d := by linarith
  have he : 10^10 * exp (d+10000) / d ≤ (M:ℝ) := Nat.le_ceil _
  have he' : (M:ℝ) < 10^10 * exp (d+10000) / d + 1 := Nat.ceil_lt_add_one (by positivity)
  have hp : (0:ℝ) < M := lt_of_lt_of_le (by positivity) he
  rw [div_le_iff₀ hd₁] at he
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hd₁] at he'
  have hlower : 10^10 * exp d ≤ (M:ℝ)*L := by
    refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_left (by linarith : d ≤ L) hp.le))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  refine ⟨Nat.cast_pos.mp hp,hlower,?_,?_⟩
  · have hh : (M:ℝ)*L ≤ 10^12*exp (d+10000) := by
      linarith only [he',mul_le_mul_of_nonneg_left (by linarith : L ≤ 10*d) hp.le,
        add_one_le_exp (d+10000),exp_pos (d+10000)]
    have hi : (10:ℝ)^11*M ≤ t := by
      apply (mul_le_mul_iff_left₀ hl).mp
      rw [ht]
      linarith only [hh,cross_shift (y := d+10000) (z := L/3+D) (c := 10^23)
        (by linarith) (by norm_num)]
    exact_mod_cast hi
  have hratio : (t:ℝ)/M ≤ exp (3*D) := by
    apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul_iff_left₀ hl).mp
    rw [ht,mul_assoc]
    have h₀ : exp d ≤ (M:ℝ)*L := by linarith only [hlower,exp_pos d]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have h₁ : 2+(t:ℝ)/M ≤ 3*exp (3*D) := by linarith only [hratio,add_one_le_exp (3*D),hd]
  refine (log_le_log (by positivity) h₁).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),hd]

private theorem cross_cutoff {n : ℕ} {L D : ℝ} (hl : (n:ℝ) = exp L)
    (hd : 10^8 ≤ D) (hd' : D ≤ 0.18*L) :
    let Y := L/3+D-100
    let X := ⌊exp Y⌋₊
    n ≤ X^3 ∧ X ≤ n ∧ Y ≤ log ((X:ℝ)+1) ∧ n/X^2 ≤ ⌊exp (L/3-1.25*D)⌋₊ := by
  intro Y X
  have hx : exp (Y-1) ≤ (X:ℝ) := by
    have hh : 2*exp (Y-1) ≤ exp Y := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (by linarith [add_one_le_exp 1] : (2:ℝ) ≤ exp 1) (exp_pos _).le) ?_
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have h₀ : 1 ≤ exp (Y-1) := one_le_exp_iff.mpr (by unfold Y; linarith)
    have h' : exp Y < (X:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh,h₀,h']
  have hx' := (exp_pos _).trans_le hx
  refine ⟨?_,?_,?_,?_⟩
  · have hh : (n:ℝ) ≤ (X:ℝ)^3 := by
      refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hx 3)
      rw [hl,← exp_nat_mul]
      apply exp_le_exp.mpr
      unfold Y
      norm_num
      linarith
    exact_mod_cast hh
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [hl]
    exact (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr (by unfold Y; linarith))
  · exact (le_log_iff_exp_le (by positivity)).mpr (Nat.lt_floor_add_one _).le
  apply Nat.le_floor
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hx')).mp
  have hh : ((n/X^2:ℕ):ℝ) * (X:ℝ)^2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n (X^2)
  refine hh.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (exp_pos _).le hx 2) (exp_pos _).le))
  rw [hl,← exp_nat_mul,← exp_add]
  apply exp_le_exp.mpr
  unfold Y
  norm_num
  linarith

/-- Uniform cutoff and reservoir estimates for both kinds of labels at
the crossover. All size and prime-count conclusions retain integer rounding. -/
theorem cross_scale :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, 1 ≤ t →
      let L := log n
      let J := log L
      let D := log t+J-L/3
      let X := ⌊exp (L/3+D-100)⌋₊
      let M₀ := reserve (L/3-D)
      let M₁ := reserve (L/3-1.25*D)
      10^8 ≤ D → D ≤ 0.18*L →
      n ≤ X^3 ∧ X ≤ n ∧ L/3+D-100 ≤ log ((X:ℝ)+1) ∧ π X ≤ t/10^12 ∧
      0 < M₀ ∧ 0 < M₁ ∧ 10^10*(M₀+M₁) ≤ t ∧ π (n/X^2) ≤ M₁/4 ∧ 10^7 ≤ t ∧
      log (2+(t:ℝ)/M₁) ≤ 10*D ∧ log (2+(t:ℝ)/M₀) ≤ 10*D ∧
      π ⌊(n:ℝ)^(1/20:ℝ)⌋₊ < min M₀ M₁/2 := by
  filter_upwards [cross_count,eventually_gt_atTop 1] with n hc hn t ht L J D X M₀ M₁ hd hd'
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < L := log_pos hn'
  have he : (n:ℝ) = exp L := (exp_log (zero_lt_one.trans hn')).symm
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht₀ : (t:ℝ)*L = exp (L/3+D) := by
    rw [show L/3+D = log t+log L by unfold D J; ring,exp_add,exp_log ht',exp_log hl]
  obtain ⟨hx,hx',hx'',h₁⟩ := cross_cutoff he hd hd'
  obtain ⟨hp₀,hm₀,ht₁,hr₀⟩ := cross_reserve hl hd hd' ht₀
    (by linarith : L/3-1.25*D ≤ L/3-D) le_rfl
  obtain ⟨hp₁,hm₁,ht₂,hr₁⟩ := cross_reserve hl hd hd' ht₀
    le_rfl (by linarith : L/3-1.25*D ≤ L/3-D)
  change 0 < M₀ at hp₀
  change 0 < M₁ at hp₁
  change 10^11*M₀ ≤ t at ht₁
  change 10^11*M₁ ≤ t at ht₂
  refine ⟨hx,hx',hx'',?_,hp₀,hp₁,by omega,?_,by omega,hr₁,hr₀,?_⟩
  · have hπ : (π X:ℝ) * L ≤ 100 * exp (L/3+D-100) :=
      hc _ (by change L/20 ≤ _; linarith)
    have hh : (π X:ℝ)*10^12 ≤ t := by
      apply (mul_le_mul_iff_left₀ hl).mp
      rw [ht₀]
      linarith only [hπ,cross_shift (y := L/3+D-100) (z := L/3+D) (c := 10^14)
        (by linarith) (by norm_num)]
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by exact_mod_cast hh)
  · have hπ := hc (L/3-1.25*D) (by change L/20 ≤ _; linarith)
    have hh : (π ⌊exp (L/3-1.25*D)⌋₊:ℝ)*4 ≤ M₁ := by
      apply (mul_le_mul_iff_left₀ hl).mp
      change _ * L ≤ _ at hπ
      change _ ≤ (M₁:ℝ)*L at hm₁
      linarith only [hπ,hm₁,exp_pos (L/3-1.25*D)]
    exact (Nat.monotone_primeCounting h₁).trans
      ((Nat.le_div_iff_mul_le (by norm_num)).mpr (by exact_mod_cast hh))
  have hsmall : (n:ℝ)^(1/20:ℝ) = exp (L/20) := by
    rw [rpow_def_of_pos (zero_lt_one.trans hn'),mul_one_div]
  rw [hsmall]
  let P := π ⌊exp (L/20)⌋₊
  have hπ : (P:ℝ)*L ≤ 100 * exp (L/20) := hc _ le_rfl
  have four {d : ℝ} {M : ℕ} (h : L/20 ≤ d) (hm : 10^10 * exp d ≤ (M:ℝ)*L) :
      4*P+2 ≤ M := by
    have hh : 4*(P:ℝ)+2 ≤ M := by
      apply (mul_le_mul_iff_left₀ hl).mp
      linarith only [hπ,hm,exp_pos (L/20),exp_le_exp.mpr h,add_one_le_exp (L/20)]
    exact_mod_cast hh
  have ha : 4*P+2 ≤ M₀ := four (by linarith) hm₀
  have hb : 4*P+2 ≤ M₁ := four (by linarith) hm₁
  change P < min M₀ M₁ / 2
  omega

end KiwiLean.P16a
