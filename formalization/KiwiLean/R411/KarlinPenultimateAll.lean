import KiwiLean.R411.MiddlePenultimate
import KiwiLean.R411.ShiftedSplice
import KiwiLean.R411.TerminalTest

/-! # The penultimate derivative, for every cap and every n ≥ 2

The recentered affine splice covers distances through 1/2. On the
remaining interval the Chebyshev mean estimate is beaten by a convex
combination of polynomials or the two-knot test.
-/
namespace KiwiLean.R411.Terminal
open Set Polynomial Polynomial.Chebyshev
open Spline (D sigma chebyshev_endpoint)

variable {n : ℕ} {τ : ℝ}

theorem middle_witness (hn : 2 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      sigma n/(2*n) + τ*(0.5+1/(2*n)) ≤ |iteratedDeriv (n-1) G 1| := by
  let v := τ/sigma n
  let F := fun t => (T ℝ n).eval t
  let H := fun t => (T ℝ (n-1:ℕ)).eval t
  have hn' : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hv : 0 ≤ v := div_nonneg hl hs.le
  have hv' : v ≤ 1 := (div_le_one hs).mpr hu
  have hf : ContDiff ℝ (n-1:ℕ) (fun t => v * F t) :=
    contDiff_const.mul (Alternation.smooth_eval _ _)
  have hh : ContDiff ℝ (n-1:ℕ) (fun t => (1-v) * H t) :=
    contDiff_const.mul (Alternation.smooth_eval _ _)
  let G := fun t => v * F t + (1-v) * H t
  have he (t : ℝ) : iteratedDeriv (n-1) G t = τ*t + (1-v)*sigma (n-1) := by
    unfold G F H
    erw [iteratedDeriv_add hf.contDiffAt hh.contDiffAt]
    rw [iteratedDeriv_const_mul_field,iteratedDeriv_const_mul_field,Spline.eval_iterated_deriv,
      Spline.eval_iterated_deriv]
    dsimp only
    rw [penultimate_eval hn',Alternation.top (by omega : 0 < n-1),←mul_assoc,
      show v * sigma n = τ from div_mul_cancel₀ _ hs.ne']
  refine ⟨G,⟨hf.add hh,?_,?_⟩,?_⟩
  · intro t ht
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hv,abs_of_nonneg (sub_nonneg.mpr hv')]
    exact (add_le_add (mul_le_of_le_one_right hv (T_bound n ht))
      (mul_le_of_le_one_right (sub_nonneg.mpr hv') (T_bound (n-1) ht))).trans_eq (by ring)
  · intro t _ s _
    rw [he,he,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg hl]
  rw [he,sigma_prev (by omega)]
  apply le_trans _ (le_abs_self _)
  have he' : v*(sigma n/(2*n)) = τ/(2*n) := by unfold v; field_simp
  have hh' : 0.5 + 1/(2*(n:ℝ)) + 1/(2*n) ≤ 1 := by
    field_simp
    linarith [show (2:ℝ) ≤ n by exact_mod_cast hn]
  linarith only [he',mul_le_mul_of_nonneg_left hh' hl,show τ/(2*n) = τ*(1/(2*n)) by ring]

theorem middle_transfer (hn : 2 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    {F : ℝ → ℝ} (hf : JetClass n τ (-1) 1 F) {e : ℝ} (he : |e| = 1) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv (n-1) F x| ≤ |iteratedDeriv (n-1) G e| := by
  have hk : n-1 < n := by omega
  have hn' : 0 < n := by omega
  obtain ⟨G,d,hg,hd,_,hbound⟩ := JetClass.left_peak_of_cap hk hf
  suffices ∃ H, JetClass n τ (-1) 1 H ∧ |iteratedDeriv (n-1) G d| ≤ |iteratedDeriv (n-1) H 1| by
    obtain ⟨H,hh,h⟩ := this
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 0+e*t ∈ Icc (-1:ℝ) 1 := by
      rw [zero_add,mem_Icc,←abs_le,abs_mul,he,one_mul]
      exact abs_le.mpr ht
    refine ⟨_,hh.move hn' he hm,fun x hx => (hbound x hx).trans ?_⟩
    rwa [moved_abs hh hk he,zero_add,←sq,←sq_abs,he,one_pow]
  rcases le_total d 0.5 with h|h
  · obtain ⟨H,hh,h⟩ := half_splice hn (by norm_num) hl hu hg ⟨hd.1,h⟩
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) 2 :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have ha : |(-1:ℝ)| = 1 := by norm_num
    refine ⟨_,hh.move hn' ha hm,?_⟩
    rwa [moved_abs hh hk ha,show (1:ℝ)+-1*1=0 by norm_num]
  obtain ⟨H,hh,hH⟩ := middle_witness hn hl hu
  exact ⟨H,hh,(middle_bound hn hl (by norm_num) hg ⟨h,by linarith [hd.2]⟩).trans hH⟩

end KiwiLean.R411.Terminal

namespace KiwiLean.R411
open Set Terminal
open Spline (D sigma)

variable {n : ℕ} {τ L : ℝ}

theorem penultimate_high_all (hn : 2 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-1) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,_,hbound⟩ := left_peak (by omega : n-1 < n) (by linarith) hf
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases le_total d 0.5 with h|h
  · obtain ⟨H,hh,hH⟩ := half_splice hn hL hs.le le_rfl hg ⟨hd.1,h⟩
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH⟩
  have h1 := middle_bound hn hs.le hL hg ⟨h,hd.2⟩
  obtain ⟨H,hh,hH⟩ := terminal_test hn
  have hn0 : 0 < n := by omega
  have hc : sigma n/(2*n) + sigma n*(0.5+1/(2*n)) ≤ sigma n*(0.5+1/n) := by
    field_simp
    linarith
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans (hc.trans hH))⟩

theorem karlin_penultimate_all (hn : 2 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-1) τ '' Icc (-1:ℝ) 1) (pointSup n (n-1) τ 1) ∧
      pointSup n (n-1) τ 1 = pointSup n (n-1) τ (-1) := by
  have hk : n-1 < n := by omega
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates hk hs he (penultimate_high_all hn (by linarith))
  have bounded (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : BddAbove (jetValues n (n-1) τ t) := by
    refine ⟨D n (n-1),?_⟩
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h'⟩ := middle_transfer hn hτ h hF abs_one
    exact (h' t ht).trans (cap_endpoint_bound hk h hG)
  have sup_le (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (e : ℝ) (he : |e| = 1) :
      pointSup n (n-1) τ x ≤ pointSup n (n-1) τ e := by
    apply csSup_le (jetValues_nonempty hτ _ _ _)
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h'⟩ := middle_transfer hn hτ h hF he
    exact (h' x hx).trans (le_csSup (bounded e (abs_le.mp he.le)) ⟨G,hG,rfl⟩)
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  refine ⟨⟨⟨1,hp,rfl⟩,?_⟩,le_antisymm (sup_le _ hp _ (by norm_num)) (sup_le _ hm _ abs_one)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact sup_le t ht _ abs_one

#print axioms karlin_penultimate_all
end KiwiLean.R411
