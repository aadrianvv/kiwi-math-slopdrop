import KiwiLean.R411.ThirdSmallData
import KiwiLean.R411.ThirdSmallTest
import KiwiLean.R411.SecondInterior

/-! # Cubic comparison for 4 ≤ n ≤ 16 at the Chebyshev cap -/
namespace KiwiLean.R411.Third
open Set Terminal
open Spline (sigma)
variable {n : ℕ} {x τ L : ℝ} {F : ℝ → ℝ}

theorem left_bound (hn : 4 ≤ n) (hu : n ≤ 16)
    (hf : JetClass n (sigma n) (-1) 1 F) (hx : x ∈ Icc (0:ℝ) (edge n))
    (hz : iteratedDeriv (n-3+1) F x = 0) :
    |iteratedDeriv (n-3) F x| ≤ price n*sigma n := by
  obtain ⟨hb,hbe,_,he,_,h1,h2,_⟩ := data hn hu
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases le_total x (base n) with h|h
  · let s := (1+base n)/(1+x)
    have hx' := hx.1
    have hs' : 1 ≤ s := (one_le_div (by positivity)).mpr (by linarith)
    have hv : 0 < s := by linarith
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : x+(t-base n)/s ∈ Icc (-1:ℝ) 1 := by
      have hh : s*(1+x) = 1+base n := div_mul_cancel₀ _ (by positivity)
      constructor
      · rw [←sub_le_iff_le_add',le_div_iff₀ hv]
        linarith [ht.1]
      rw [←le_sub_iff_add_le',div_le_iff₀ hv]
      linarith [ht.2]
    have hc : s^(n-3)*(sigma n*error n (base n)) ≤ price n*sigma n := by
      rw [←mul_assoc,mul_comm _ (sigma n),mul_assoc,mul_comm (price n)]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h1) hs.le
      have hh : s ≤ 1+base n := div_le_self (by positivity) (by linarith)
      have := show 0 ≤ error n (base n) by unfold error; positivity
      gcongr
    apply transport hn hs.le le_rfl hf hz hs' ⟨hb,by linarith⟩ hm _ (Or.inl hc)
    exact hc.trans (le_mul_of_one_le_right
      ((by unfold error; positivity : 0 ≤ s^(n-3)*(sigma n*error n (base n))).trans hc)
      (one_le_pow₀ hs'))
  have hp := hb.trans_le h
  have hc : error n x ≤ price n := by unfold error; refine le_trans ?_ h2; gcongr; exact hx.2
  have hh : sigma n*error n x ≤ price n*sigma n := by
    rw [mul_comm (price n)]
    exact mul_le_mul_of_nonneg_left hc hs.le
  exact compare hn hs.le le_rfl hf ⟨hp,by linarith [hx.2]⟩ hz hh (Or.inl hh)

theorem high_stationary (hn : 4 ≤ n) (hu : n ≤ 16)
    (hf : JetClass n (sigma n) (-1) 1 F) (hx : x ∈ Icc (0:ℝ) 1)
    (hz : iteratedDeriv (n-3+1) F x = 0) :
    |iteratedDeriv (n-3) F x| ≤ 0.064*sigma n := by
  obtain ⟨_,_,he,_,hp,_,_,h1,h2⟩ := data hn hu
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases le_total x (edge n) with h|h
  · exact (left_bound hn hu hf ⟨hx.1,h⟩ hz).trans (mul_le_mul_of_nonneg_right hp hs.le)
  rcases le_total x 0.78 with h'|h'
  · have hc : offset n ≤ 1/12 := by
      have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
      unfold offset
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hl := he.trans h
    have hv : 0 < x := by linarith
    have ho : 0 ≤ offset n := by
      have hn' : 4 ≤ (n:ℝ) := by exact_mod_cast hn
      exact one_div_nonneg.mpr (by linarith)
    have he' : error n x ≤ 0.064 := by
      unfold error
      refine le_trans (b := (0.78:ℝ)^3/12+(1/12)^2/0.5) ?_ (by norm_num)
      gcongr
    have hh : sigma n*error n x ≤ 0.064*sigma n := by
      rw [mul_comm (0.064:ℝ)]
      exact mul_le_mul_of_nonneg_left he' hs.le
    exact compare hn hs.le le_rfl hf ⟨hv,hx.2⟩ hz hh (Or.inl hh)
  have ih : (1.125:ℝ)^(n-3)*(sigma n*error n 1) ≤ 0.064*sigma n*1.125^n := by
    rw [show (1.125:ℝ)^n = 1.125^(n-3)*1.125^3 by rw [←pow_add,Nat.sub_add_cancel (by omega : 3 ≤ n)]]
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1.125^(n-3)*sigma n by positivity)]
  refine transport hn hs.le le_rfl hf hz (by norm_num : (1:ℝ) ≤ 1.125) ⟨by norm_num,le_rfl⟩
    (fun t ht => ⟨by rw [←sub_le_iff_le_add',le_div_iff₀ (by norm_num)]; linarith [ht.1],by rw [←le_sub_iff_add_le',div_le_iff₀ (by norm_num)]; linarith [ht.2,hx.2]⟩) ih (Or.inr ?_)
  rw [mul_comm (cancel n 1*n)]
  exact ih.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem small_high (hn : 4 ≤ n) (hu : n ≤ 16) (hL : 2 ≤ L) :
    EndpointDominates n (n-3) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (by omega : n-3 < n) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · subst d
    exact ⟨G,hg,hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  obtain ⟨H,x,hH,hx,hz',he⟩ := stationary_localize (by omega) hL hg hd (by norm_num) hz
  rw [sub_zero] at hx
  have h1 := high_stationary hn hu hH hx hz'
  obtain ⟨K,hK,hh⟩ := small_test hn hu
  exact ⟨K,hK.restrict L,fun t ht => (hbound t ht).trans (he.le.trans (h1.trans hh))⟩

#print axioms small_high
end KiwiLean.R411.Third
