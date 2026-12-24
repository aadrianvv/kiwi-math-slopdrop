import KiwiLean.R411.QuarticComparison
import KiwiLean.R411.ThirdSmallHigh
import KiwiLean.R411.KarlinThird

/-! # The third-last derivative, all n ≥ 4, every cap -/
namespace KiwiLean.R411
open Set Terminal
open Spline (D sigma)
variable {n : ℕ} {τ x B : ℝ} {F : ℝ → ℝ}

namespace Third

theorem third_step (hn : 4 ≤ n) :
    (6*(n:ℝ)-9)*D n (n-3) = (2*(n:ℝ)-5)*D n (n-2) := by
  have he := Spline.D_step (by omega : n-3 < n)
  rw [show n-3+1=n-2 by omega,Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat] at he
  linarith only [he]

theorem third_lower (hn : 5 ≤ n) : 0.1*sigma n ≤ D n (n-3) := by
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  have h2 : 0.43*sigma n ≤ D n (n-2) := by
    rw [second_D (by omega)]
    field_simp
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6*n-9 by linarith)
  rw [third_step (by omega)]
  linarith only [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 2*n-5 by linarith),
    mul_le_mul_of_nonneg_right hn' hs.le,hs]

theorem previous (hn : 4 ≤ n) : D (n-1) (n-3) = price n * sigma n := by
  have hn0 : 0 < n := by omega
  have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < (n:ℝ)-2 := by linarith
  rw [show n-3 = n-1-2 by omega,second_D (by omega),sigma_prev (by omega),
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,show (n:ℝ)-1-1=n-2 by ring,price]
  ring

theorem error_bounds (hn : 5 ≤ n) (hx : x ∈ Icc (0.5:ℝ) 1) :
    error n x ≤ 0.1 ∧ error n x ≤ cancel n x * n * price n := by
  have hn' : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  have h0 : 0 < x := by linarith [hx.1]
  have ho : 0 ≤ offset n := by unfold offset; positivity
  have ho' : offset n ≤ 0.0625 := by unfold offset; field_simp; linarith
  have h1 : (0.25:ℝ) ≤ x^2 := by nlinarith [hx.1]
  have h2 : x^2 ≤ 1 := pow_le_one₀ h0.le hx.2
  have h3 : 5/24 ≤ (n:ℝ)*price n := by unfold price; field_simp; linarith
  constructor
  · unfold error
    refine le_trans (b := (1:ℝ)^3/12+0.0625^2/0.5) ?_ (by norm_num)
    have := hx.1
    have := hx.2
    gcongr
  rw [mul_assoc]
  apply le_of_mul_le_mul_left _ h0
  rw [←mul_assoc x (cancel n x),show x*cancel n x = x^2/2-offset n by
    unfold cancel; field_simp,
    show x*error n x = x^4/12+(offset n)^2 by unfold error; field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

theorem small_point (hn : 4 ≤ n) (hu : n ≤ 16) (hl : 0 ≤ τ) (ht : τ ≤ sigma n)
    (hf : JetClass n τ (-1) 1 F) (hx : x ∈ Icc (0:ℝ) 1)
    (hz : iteratedDeriv (n-3+1) F x = 0)
    (hB : D (n-1) (n-3) ≤ B) (hC : τ/sigma n*D n (n-3) ≤ B) :
    |iteratedDeriv (n-3) F x| ≤ B := by
  rw [previous hn] at hB
  rcases le_total x (edge n) with he|he
  · exact (left_bound hn hu (hf.mono ht) ⟨hx.1,he⟩ hz).trans hB
  rcases hn.eq_or_lt with h|h
  · subst n
    norm_num [edge,edgeQ] at he
    norm_num [price,sigma,D,Nat.factorial] at hB hC
    exact quartic_compare hl hf ⟨by linarith,hx.2⟩ hz (by linarith) (by linarith)
  have he' := (data hn hu).2.2.1.trans he
  obtain ⟨h1,h2⟩ := error_bounds h ⟨he',hx.2⟩
  have hs : 0 < sigma n := by unfold sigma; positivity
  apply compare hn hl ht hf ⟨by linarith,hx.2⟩ hz
  · refine (mul_le_mul_of_nonneg_left h1 hl).trans (le_trans ?_ hC)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (third_lower h) (by positivity : 0 ≤ τ/sigma n))
    field_simp
    exact le_rfl
  right
  have hp : 0 < x := by linarith
  have hc : 0 < cancel n x*n := pos_of_mul_pos_left
    ((show 0 < error n x by unfold error; positivity).trans_le h2)
    (by unfold price; have h3 : (5:ℝ) ≤ n := by exact_mod_cast h
        have h4 : (0:ℝ) < (n:ℝ)-2 := by linarith
        field_simp; linarith)
  linarith only [mul_le_mul_of_nonneg_left hB hc.le,mul_le_mul_of_nonneg_left h2 hs.le]

theorem small_low (hn : 4 ≤ n) (hu : n ≤ 16) (hl : 0 ≤ τ) (ht : τ ≤ sigma n) :
    StationaryCap n (n-3) τ := by
  intro F d hf hd hz
  obtain ⟨G,x,hg,hx,hz',he⟩ := stationary_localize (by omega) (by norm_num) hf
    (a := 0) ⟨hd.1.le,by linarith [hd.2]⟩ (by norm_num) hz
  rw [sub_zero] at hx
  obtain ⟨H,hh,h⟩ := cap_witness (by omega : n-3+1 < n) hl ht
  have hn0 : 0 < n := by omega
  have hp : 0 < D n (n-3) := by unfold D; positivity
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  exact ⟨H,hh,he.le.trans (small_point hn hu hl ht hg hx hz'
    ((div_le_div_iff_of_pos_right hp).mp h1) ((le_div_iff₀ hp).mp h2))⟩

end Third

theorem karlin_third_last_all (hn : 4 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-3) τ '' Icc (-1:ℝ) 1) (pointSup n (n-3) τ 1) ∧
      pointSup n (n-3) τ 1 = pointSup n (n-3) τ (-1) := by
  rcases le_or_gt 17 n with hu|hu
  · exact karlin_third_last_of_seventeen hu hτ
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (Third.small_high hn (by omega) (by linarith))
  exact karlin_of_cap (by omega) hτ h (Third.small_low hn (by omega) hτ h)

#print axioms karlin_third_last_all
end KiwiLean.R411
