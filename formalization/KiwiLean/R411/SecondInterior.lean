import KiwiLean.R411.QuadraticMean

/-! # Interior stationary jets of order n−2 -/
namespace KiwiLean.R411.Terminal
open Set
open Spline (sigma)

variable {n m : ℕ} {a b c M v τ L d : ℝ} {F : ℝ → ℝ}

theorem terminal_mean_of_hundred (hn : 100 ≤ n) (hm : n-4 ≤ m) (hk : m < n)
    (hf : JetClass n τ (-1) 1 F) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : ∀ s : ℝ, |s| = 1 → ∃ z, |z| ≤ c ∧
      ∀ t ∈ Icc (-1:ℝ) 1, s*M ≤ s*iteratedDeriv m F t + a + b*t^2 + z*t) :
    |M| ≤ sigma m + a + 0.525*(b+c)/n := by
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m+4 := by exact_mod_cast (show n ≤ m+4 by omega)
  have hn0 : 0 < n := by omega
  have h := quadratic_abs_mean (by omega : 0 < m)
    (hf.1.of_le (by exact_mod_cast (show m ≤ n-1 by omega))) hf.2.1 hb hv
  have h1 : (b+c)/(2*((m:ℝ)+1)) ≤ 0.519*(b+c)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 1.038*(m+1) by linarith)
      (show 0 ≤ b+c by positivity)]
  have h2 : b/(2*((m:ℝ)+1)*(m+2)) ≤ 0.006*(b+c)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (n:ℝ) ≤ 0.012*(m+1)*(m+2) := by nlinarith
    linarith only [mul_le_mul (show b ≤ b+c by linarith) hh (by positivity) (by positivity)]
  rw [show 0.525*(b+c)/(n:ℝ) = 0.519*(b+c)/n + 0.006*(b+c)/n by ring]
  linarith only [h,h1,h2]

theorem sigma_second (hn : 3 ≤ n) :
    sigma (n-2) = sigma n/(4*n*((n:ℝ)-1)) := by
  rw [show n-2 = n-1-1 by omega,sigma_prev (by omega),sigma_prev (by omega),
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,←div_mul_eq_div_div]
  ring

theorem second_interior_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.8/n))
    (hz : iteratedDeriv (n-1) F v = 0) :
    |iteratedDeriv (n-2) F v| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+0.94/n) := by
  have hn0 : 0 < n := by omega
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hv0 := hv.1
  have hv' : v ≤ 0.508 := hv.2.trans (by
    rw [←le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    linarith)
  have hvs : v^2 ≤ 0.25+0.81/n := by
    have hh := hv.2
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)] at hh
    rw [←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ v+0.5 by linarith)]
  have hg (t : ℝ) : HasDerivAt (iteratedDeriv (n-2) F) (iteratedDeriv (n-1) F t) t := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hf.1).2 (n-2) (by omega) t).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hg
  rw [←sigma_second (by omega)]
  refine (terminal_mean_of_hundred (m := n-2) (a := τ*v^2/2) (b := τ/2) (c := τ*v) hn
    (by omega) (by omega) hf (by positivity) (by positivity) ?_).trans ?_
  · intro s hs
    refine ⟨-(τ*v),by rw [abs_neg,abs_of_nonneg (by positivity)],?_⟩
    intro t ht
    have h := quadratic_remainder (d := v) ⟨by linarith,by linarith⟩ ht hg hf.2.2
    rw [hz,zero_mul,sub_zero,abs_sub_comm] at h
    have hh := le_abs_self (s*(iteratedDeriv (n-2) F v - iteratedDeriv (n-2) F t))
    rw [abs_mul,hs,one_mul] at hh
    linarith only [h,hh]
  have h1 : v^2/2 + 0.525*(1/2+v)/n ≤ 0.125+0.94/n := by
    field_simp at hvs ⊢
    linarith
  linarith only [mul_le_mul_of_nonneg_left h1 hτ,
    show 0.525*(τ/2+τ*v)/n = τ*(0.525*(1/2+v)/n) by ring]

theorem stationary_localize (hk : m+1 < n) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc a (L/2)) (ha : a ≤ 1)
    (hz : iteratedDeriv (m+1) F d = 0) :
    ∃ G v, JetClass n τ (-1) 1 G ∧ v ∈ Icc 0 (1-a) ∧ iteratedDeriv (m+1) G v = 0 ∧
      |iteratedDeriv m F d| = |iteratedDeriv m G v| := by
  let c := max 1 d
  let v := c-d
  have hc : c+1 ≤ L := by
    rw [←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hd.2])
  have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : c+(-1)*t ∈ Icc (0:ℝ) L :=
    ⟨by linarith [ht.2,show 1 ≤ c from le_max_left _ _],by linarith [ht.1]⟩
  have hs : |(-1:ℝ)| = 1 := by norm_num
  have he : c+-1*v=d := by unfold v; ring
  refine ⟨_,v,hf.move (by omega) hs hm,⟨sub_nonneg.mpr (le_max_right _ _),
    sub_le_iff_le_add.mpr (max_le (by linarith [hd.1]) (by linarith))⟩,?_,?_⟩
  · rw [rescale_jet hf.1 hk,he,hz,mul_zero]
  rw [moved_abs hf (by omega) hs,he]

theorem second_far_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc ((0.5:ℝ)-0.8/n) (L/2))
    (hz : iteratedDeriv (n-2+1) F d = 0) :
    |iteratedDeriv (n-2) F d| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+0.94/n) := by
  obtain ⟨G,v,hg,hv,hz',he⟩ := stationary_localize (by omega) hL hf hd
    (by linarith [show (0:ℝ) ≤ 0.8/n by positivity]) hz
  rw [show n-2+1 = n-1 by omega] at hz'
  rw [he]
  exact second_interior_of_hundred hn hτ hg ⟨hv.1,by linarith [hv.2]⟩ hz'

theorem terminal_mean (hn : 256 ≤ n) (hm : n-3 ≤ m) (hk : m < n)
    (hf : JetClass n τ (-1) 1 F) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hv : ∀ s : ℝ, |s| = 1 → ∃ z, |z| ≤ c ∧
      ∀ t ∈ Icc (-1:ℝ) 1, s*M ≤ s*iteratedDeriv m F t + a + b*t^2 + z*t) :
    |M| ≤ sigma m + a + 0.515*(b+c)/n := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m+3 := by exact_mod_cast (show n ≤ m+3 by omega)
  have hn0 : 0 < n := by omega
  have h := quadratic_abs_mean (by omega : 0 < m)
    (hf.1.of_le (by exact_mod_cast (show m ≤ n-1 by omega))) hf.2.1 hb hv
  have h1 : (b+c)/(2*((m:ℝ)+1)) ≤ 0.51*(b+c)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 1.02*(m+1) by linarith)
      (show 0 ≤ b+c by positivity)]
  have h2 : b/(2*((m:ℝ)+1)*(m+2)) ≤ 0.005*(b+c)/n := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hh : (n:ℝ) ≤ 0.01*(m+1)*(m+2) := by nlinarith
    linarith only [mul_le_mul (show b ≤ b+c by linarith) hh (by positivity) (by positivity)]
  rw [show 0.515*(b+c)/(n:ℝ) = 0.51*(b+c)/n + 0.005*(b+c)/n by ring]
  linarith only [h,h1,h2]

theorem second_interior (hn : 256 ≤ n) (hτ : 0 ≤ τ)
    (hf : JetClass n τ (-1) 1 F) (hv : v ∈ Icc (0:ℝ) (0.5+0.8/n))
    (hz : iteratedDeriv (n-1) F v = 0) :
    |iteratedDeriv (n-2) F v| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+0.94/n) :=
  second_interior_of_hundred (by omega) hτ hf hv hz

theorem second_far (hn : 256 ≤ n) (hτ : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hd : d ∈ Icc ((0.5:ℝ)-0.8/n) (L/2))
    (hz : iteratedDeriv (n-2+1) F d = 0) :
    |iteratedDeriv (n-2) F d| ≤ sigma n/(4*n*((n:ℝ)-1)) + τ*(0.125+0.94/n) :=
  second_far_of_hundred (by omega) hτ hL hf hd hz

#print axioms second_far_of_hundred
end KiwiLean.R411.Terminal
