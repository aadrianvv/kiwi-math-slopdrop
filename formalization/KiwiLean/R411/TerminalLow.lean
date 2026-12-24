import KiwiLean.R411.TerminalInterior

/-! # The penultimate derivative below the Chebyshev cap -/
namespace KiwiLean.R411.Terminal
open Set Polynomial Polynomial.Chebyshev
open Spline (D sigma chebyshev_endpoint)

variable {n : ℕ} {τ : ℝ}

theorem convex_witness_of_hundred (hn : 100 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      sigma n/(2*n) + τ*(0.5+1.47/n) ≤ |iteratedDeriv (n-1) G 1| := by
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
  have hh' : 0.5 + 1.47/(n:ℝ) + 1/(2*n) ≤ 1 := by
    field_simp
    linarith [show (100:ℝ) ≤ n by exact_mod_cast hn]
  linarith only [he',mul_le_mul_of_nonneg_left hh' hl,show τ/(2*n) = τ*(1/(2*n)) by ring]

theorem low_transfer_of_hundred (hn : 100 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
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
  rcases le_total d (0.5-0.4/n) with h|h
  · obtain ⟨H,hh,h⟩ := splice_endpoint_of_hundred hn (by norm_num) hl hu hg ⟨hd.1,h⟩
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) 2 :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have ha : |(-1:ℝ)| = 1 := by norm_num
    refine ⟨_,hh.move hn' ha hm,?_⟩
    rwa [moved_abs hh hk ha,show (1:ℝ)+-1*1=0 by norm_num]
  obtain ⟨H,hh,hH⟩ := convex_witness_of_hundred hn hl hu
  exact ⟨H,hh,(far_bound_of_hundred hn hl (by norm_num) hg ⟨h,by linarith [hd.2]⟩).trans hH⟩

theorem convex_witness (hn : 256 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      sigma n/(2*n) + τ*(0.5+1.47/n) ≤ |iteratedDeriv (n-1) G 1| :=
  convex_witness_of_hundred (by omega) hl hu

theorem low_transfer (hn : 256 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    {F : ℝ → ℝ} (hf : JetClass n τ (-1) 1 F) {e : ℝ} (he : |e| = 1) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
    ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv (n-1) F x| ≤ |iteratedDeriv (n-1) G e| :=
  low_transfer_of_hundred (by omega) hl hu hf he

#print axioms low_transfer_of_hundred
end KiwiLean.R411.Terminal
