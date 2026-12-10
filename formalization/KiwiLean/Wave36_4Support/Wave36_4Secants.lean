module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators Topology
open Filter
namespace KiwiLean.Wave36_4

theorem telescoping_forward (f : ℕ → ℝ) (n k : ℕ) :
    (∑ i ∈ Finset.range k, (f (n+i+1) - f (n+i))) = f (n+k)-f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ,ih]; simp only [Nat.add_assoc]; ring

/-- Antitone increments are bounded by the two secants, with backward
and forward step lengths left independent. -/
theorem antitone_increment_between_secants (f : ℕ → ℝ)
    (h : Antitone (fun n => f (n+1)-f n)) (n k j : ℕ)
    (hk : k ≤ n) (hk0 : 0 < k) (hj0 : 0 < j) :
    (f (n+j)-f n)/(j:ℝ) ≤ f (n+1)-f n ∧
    f (n+1)-f n ≤ (f n-f (n-k))/(k:ℝ) := by
  have K : (0:ℝ) < k := by exact_mod_cast hk0
  have J : (0:ℝ) < j := by exact_mod_cast hj0
  constructor
  · rw [div_le_iff₀ J,← telescoping_forward f n j]
    calc
      _ ≤ ∑ _i ∈ Finset.range j, (f (n+1)-f n) := by
        apply Finset.sum_le_sum
        intro i _
        exact h (Nat.le_add_right n i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
  · rw [le_div_iff₀ K]
    have hn : n-k+k=n := Nat.sub_add_cancel hk
    have H := telescoping_forward f (n-k) k
    rw [hn] at H
    rw [← H]
    calc
      _ = ∑ _i ∈ Finset.range k, (f (n+1)-f n) := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hI := Finset.mem_range.mp hi
        exact h (show n-k+i ≤ n by omega)


noncomputable def scaledSecant (f : ℕ → ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt n*(f m-f n)/((m:ℝ)-n)

theorem normalized_secant (f : ℕ → ℝ) (m n : ℕ)
    (hm : 0 < m) (hn : 0 < n) :
    scaledSecant f m n =
      (f m / Real.sqrt m * Real.sqrt ((m:ℝ)/n) - f n / Real.sqrt n)/(((m:ℝ)/n)-1) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have HS : (Real.sqrt (n:ℝ))^2 = n := Real.sq_sqrt hn'.le
  have hM : Real.sqrt (m:ℝ) ≠ 0 := (Real.sqrt_pos.2 hm').ne'
  have hN : Real.sqrt (n:ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  unfold scaledSecant
  rw [Real.sqrt_div hm'.le]
  have H : (m:ℝ)/n-1 = ((m:ℝ)-n)/n := by field_simp
  rw [H,div_div_eq_mul_div]
  have H' : (f m / Real.sqrt m * (Real.sqrt m/Real.sqrt n) - f n/Real.sqrt n) * n =
      Real.sqrt n*(f m-f n) := by
    field_simp [hM,hN]
    nth_rw 1 [← HS]
    ring
  rw [H']

theorem scaled_secant_tendsto (f : ℕ → ℝ)
    (hf : Tendsto (fun n => f n/Real.sqrt n) atTop (𝓝 2))
    (c : ℝ) (hc : 0 < c) (h1 : c ≠ 1) :
    Tendsto (fun n : ℕ => scaledSecant f ⌊c*(n:ℝ)⌋₊ n)
      atTop (𝓝 (2/(Real.sqrt c+1))) := by
  let m (n : ℕ) := ⌊c*(n:ℝ)⌋₊
  have hTop : Tendsto m atTop atTop := tendsto_nat_floor_mul_atTop c hc
  have hRat : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 c) := by
    exact (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
  have hR := ((hf.comp hTop).mul (hRat.sqrt)).sub hf
  have hDiv := hR.div (hRat.sub (tendsto_const_nhds (x := (1:ℝ)))) (sub_ne_zero.mpr h1)
  have he : (2*Real.sqrt c-2)/(c-1) = 2/(Real.sqrt c+1) := by
    have H := Real.sq_sqrt hc.le
    have H' : Real.sqrt c+1 ≠ 0 := by positivity
    field_simp [sub_ne_zero.mpr h1,H']
    ring_nf
    rw [H]
  rw [he] at hDiv
  refine hDiv.congr' ?_
  have hM : ∀ᶠ n in atTop, 0 < m n := hTop.eventually_gt_atTop 0
  filter_upwards [hM,eventually_gt_atTop (0:ℕ)] with n hm hn
  exact (normalized_secant f _ _ hm hn).symm

theorem limit_scaled_increment (f : ℕ → ℝ)
    (h : Antitone (fun n => f (n+1)-f n))
    (hf : Tendsto (fun n => f n/Real.sqrt n) atTop (𝓝 2)) :
    Tendsto (fun n : ℕ => Real.sqrt n*(f (n+1)-f n)) atTop (𝓝 1) := by
  let φ (x : ℝ) := 2/(Real.sqrt x+1)
  have hCont : ContinuousAt φ 1 := by
    apply continuousAt_const.div (by fun_prop)
    simp
  have hφ : φ 1=1 := by norm_num [φ]
  have hBelow (l : ℝ) (hl : l<1) : ∃ c : ℝ, 1<c ∧ l<φ c := by
    have H := hCont.tendsto.eventually_const_lt (hφ ▸ hl)
    have H' := H.filter_mono (nhdsWithin_le_nhds : 𝓝[Set.Ioi 1] (1:ℝ) ≤ 𝓝 1)
    have HS : ∀ᶠ x in 𝓝[Set.Ioi 1] (1:ℝ), x ∈ Set.Ioi (1:ℝ) := self_mem_nhdsWithin
    obtain ⟨c,hc,hc'⟩ := (HS.and H').exists
    exact ⟨c,hc,hc'⟩
  have hAbove (r : ℝ) (hr : 1<r) : ∃ c : ℝ, 0<c ∧ c<1 ∧ φ c<r := by
    have H := hCont.tendsto.eventually_lt_const (hφ ▸ hr)
    have H' := H.filter_mono (nhdsWithin_le_nhds : 𝓝[Set.Iio 1] (1:ℝ) ≤ 𝓝 1)
    have Hz : ∀ᶠ x in 𝓝[Set.Iio 1] (1:ℝ), 0<x :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    have HS : ∀ᶠ x in 𝓝[Set.Iio 1] (1:ℝ), x ∈ Set.Iio (1:ℝ) := self_mem_nhdsWithin
    obtain ⟨c,hc,hc',hcr⟩ := (Hz.and (HS.and H')).exists
    exact ⟨c,hc,hc',hcr⟩
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨c,hc,hL⟩ := hBelow l hl
    have hc' : 0<c := by linarith
    have H := (scaled_secant_tendsto f hf c hc' hc.ne').eventually_const_lt hL
    have hRat : Tendsto (fun n : ℕ => (⌊c*(n:ℝ)⌋₊ : ℝ)/n) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc'.le).comp tendsto_natCast_atTop_atTop
    filter_upwards [H,hRat.eventually_const_lt hc,eventually_gt_atTop (0:ℕ)] with n hSec hRat hn
    let m := ⌊c*(n:ℝ)⌋₊
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    change 1 < (m:ℝ)/n at hRat
    have hm : n<m := by
      have hh := (lt_div_iff₀ hn').mp hRat
      simp only [one_mul] at hh
      exact_mod_cast hh
    have HJ := (antitone_increment_between_secants f h n n (m-n) le_rfl hn (by omega)).1
    rw [Nat.add_sub_of_le hm.le,Nat.cast_sub hm.le] at HJ
    exact hSec.trans_le (by unfold scaledSecant; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left HJ (Real.sqrt_nonneg _))
  · intro r hr
    obtain ⟨c,hc,hc',hR⟩ := hAbove r hr
    have H := (scaled_secant_tendsto f hf c hc hc'.ne).eventually_lt_const hR
    have hRat : Tendsto (fun n : ℕ => (⌊c*(n:ℝ)⌋₊ : ℝ)/n) atTop (𝓝 c) :=
      (tendsto_nat_floor_mul_div_atTop hc.le).comp tendsto_natCast_atTop_atTop
    filter_upwards [H,hRat.eventually_lt_const hc',eventually_gt_atTop (0:ℕ)] with n hSec hRat hn
    let m := ⌊c*(n:ℝ)⌋₊
    have hn' : (0:ℝ)<n := by exact_mod_cast hn
    change (m:ℝ)/n < 1 at hRat
    have hm : m<n := by
      have hh := (div_lt_iff₀ hn').mp hRat
      simp only [one_mul] at hh
      exact_mod_cast hh
    have HJ := (antitone_increment_between_secants f h n (n-m) n
      (Nat.sub_le n m) (by omega) hn).2
    rw [show n-(n-m)=m by omega,Nat.cast_sub hm.le] at HJ
    have HE : (f n-f m)/((n:ℝ)-m) = (f m-f n)/((m:ℝ)-n) := by
      rw [← neg_sub (f n) (f m),← neg_sub (n:ℝ) (m:ℝ),neg_div_neg_eq]
    rw [HE] at HJ
    exact lt_of_le_of_lt (by unfold scaledSecant; rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left HJ (Real.sqrt_nonneg _)) hSec

#print axioms limit_scaled_increment
end KiwiLean.Wave36_4
