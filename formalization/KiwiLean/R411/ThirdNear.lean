import KiwiLean.R411.ThirdNumeric
import KiwiLean.R411.KarlinHigh
import KiwiLean.R411.SecondSplice

/-! # The initial interval for the third-last derivative, 17 ≤ n < 100 -/
namespace KiwiLean.R411.Third
open Set Polynomial Collar
open Spline (D sigma D_step)

variable {n k m : ℕ} {d L : ℝ} {F : ℝ → ℝ} {z : ℕ → ℝ}

theorem third_ratio (hl : 17 ≤ n) : 0.13*sigma n ≤ D n (n-3) ∧ D n (n-3) ≤ sigma n/6 := by
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hl
  have hn : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have h2 : 0.48*sigma n ≤ D n (n-2) ∧ D n (n-2) ≤ 0.5*sigma n := by
    rw [Terminal.second_D (by omega)]
    constructor <;> field_simp <;> linarith
  have he := D_step (by omega : n-3 < n)
  rw [show n-3+1=n-2 by omega,Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat] at he
  constructor <;> apply le_of_mul_le_mul_left _ (show (0:ℝ) < 6*n-9 by linarith)
  · linarith only [he,mul_le_mul_of_nonneg_left h2.1 (show (0:ℝ) ≤ 2*n-5 by linarith),
      mul_le_mul_of_nonneg_right hn' hs.le,hs]
  linarith only [he,mul_le_mul_of_nonneg_left h2.2 (show (0:ℝ) ≤ 2*n-5 by linarith),hs]

theorem controls (hl : 17 ≤ n) (hu : n < 100) (hk : k+3 = n)
    (hd : d ∈ Ioc 0 (cutoff n)) (hc : Capped n (d/cutoff n*breadth n) m z) :
    |(derivative^[k] (term m z)).eval d| ≤ |(derivative^[k] (term m z)).eval 0| := by
  let a := d/cutoff n
  have hp := hd.1.trans_le hd.2
  have hb := hp.trans (certificate hl hu).2.1
  have ha : a ∈ Ioc (0:ℝ) 1 :=
    ⟨div_pos hd.1 hp,(div_le_one hp).mpr hd.2⟩
  have he := hc.phi_le (u := 0.3) ha hb (by norm_num)
  apply derivative_comparison (x := -(a*0.3)) (term_splits _ _)
    (fun i => (neg_neg_of_pos (mul_pos ha.1 (by norm_num : (0:ℝ) < 0.3))).trans_le
      (hc.nonneg (mul_pos ha.1 hb).le i)) hd.1.le (by linarith [hd.1,ha.1]) (by omega)
  rw [show d/2 - -(a*0.3) = (0.3+cutoff n/2)*a by unfold a; field_simp; ring,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_lt ?_
  linarith only [barrier_bound hl hu,show (k:ℝ)+3=n by exact_mod_cast hk]

theorem gain (hl : 17 ≤ n) (hu : n < 100) (hd : d ∈ Ioc 0 (cutoff n)) :
    Gain n (n-3) (d/cutoff n*breadth n) d := by
  let b := d/cutoff n*breadth n
  obtain ⟨hr,hrb,_,_,_,hc,_⟩ := certificate hl hu
  have h := hd.1
  have hn : 0 < n := by omega
  have hb := hr.trans hrb
  have hp : 0 < b := by unfold b; positivity
  have hw : b ≤ breadth n := mul_le_of_le_one_left hb.le ((div_le_one hr).mpr hd.2)
  have he : d/b = cutoff n/breadth n := by unfold b; field_simp
  change 2 * b^(n-3) * _ * _ / _ < 1 - (1-d/b)^(n-(n-3))
  rw [he,show n-(n-3)=3 by omega]
  refine lt_of_le_of_lt ?_ hc
  have h1 : 2*b^(n-3)*(Nat.factorial 3:ℝ)*D n (n-3)/n.factorial ≤
      2*b^(n-3)*(Nat.factorial 3:ℝ)*(sigma n/6)/n.factorial := by
    have := (third_ratio hl).2
    gcongr
  refine h1.trans ?_
  have h2 : 2*b^(n-3)*(Nat.factorial 3:ℝ)*(sigma n/6)/n.factorial = 8*(2*b)^(n-3) := by
    rw [show (Nat.factorial 3:ℝ) = 6 by norm_num [Nat.factorial],sigma,
      show (2:ℝ)^(n-1) = 2^(n-3)*2^2 by rw [←pow_add,show n-3+2=n-1 by omega],mul_pow]
    field_simp
    ring
  rw [h2]
  gcongr

theorem near (hl : 17 ≤ n) (hu : n < 100) (hd : d ∈ Ioc 0 (cutoff n))
    (hL : 2 ≤ L) (hf : IntervalAdmissible n 0 L F) :
    ∃ G : ℝ → ℝ, IntervalAdmissible n 0 L G ∧
      |iteratedDeriv (n-3) F d| < |iteratedDeriv (n-3) G 0| := by
  let b := d/cutoff n*breadth n
  obtain ⟨hr,hrb,hb,hc,_⟩ := certificate hl hu
  have h := hd.1
  have hb' := hr.trans hrb
  have hw : b ≤ breadth n := mul_le_of_le_one_left hb'.le ((div_le_one hr).mpr hd.2)
  have hd' : d ≤ b := by
    unfold b
    rw [div_mul_eq_mul_div,le_div_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hrb.le h.le
  have hm : b ∈ Ioc (0:ℝ) (7/15) := ⟨h.trans_le hd',hw.trans hb⟩
  have hrad : (n:ℝ)*(2*b)^(n-1) < 1 := by
    have := hm.1
    refine lt_of_le_of_lt ?_ hc
    gcongr
  have hh := (alternant_of_radius (by omega) hrad hL hm).pairs (by omega) hL hm
  have ht : ControlsTerms n (n-3) b d := fun hc => controls hl hu (by omega) hd hc
  have he := hh.dominance_of_terms (by omega) ⟨h,hd'⟩ ht
  exact Collar.compare (by omega) hL ⟨hm.1,by linarith [hm.2]⟩ ⟨h.le,hd'⟩
    (gain hl hu hd) he hf

#print axioms near
end KiwiLean.R411.Third
