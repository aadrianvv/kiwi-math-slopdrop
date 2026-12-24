import KiwiLean.R411.ThirdCenters
import KiwiLean.R411.ThirdNear
import KiwiLean.R411.CapWitness

/-! # The third-last derivative at an interior stationary point -/
noncomputable section
namespace KiwiLean.R411.Third
open Set Terminal
open Spline (D sigma)
variable {n : ℕ} {τ v d L : ℝ} {F : ℝ → ℝ}

def limit (n : ℕ) (v τ : ℝ) :=
  sigma (n-3) + (sigma n/(2*n)+0.173*τ+τ/3)/(4*((n:ℝ)-2)) +
    v*(sigma (n-2) + τ/(4*((n:ℝ)-1)))/2 + τ*v^3/12

theorem outer (hn : 17 ≤ n) (hl : 0 ≤ τ) (hL : 2 ≤ L)
    (hf : JetClass n τ 0 L F) (hv : v ∈ Icc (0:ℝ) 1) (hd : d ∈ Icc (1-v) (L/2))
    (hz : iteratedDeriv (n-3+1) F d = 0) :
    |iteratedDeriv (n-3) F d| ≤ limit n v τ := by
  obtain ⟨G,t,hG,ht,hz',he⟩ := stationary_localize (by omega) hL hf hd
    (by linarith [hv.1]) hz
  rw [sub_sub_cancel] at ht
  rw [show n-3+1=n-2 by omega] at hz'
  rw [he]
  let g := iteratedDeriv (n-3) G
  let h := iteratedDeriv (n-2) G
  let j := iteratedDeriv (n-1) G
  have hg (x : ℝ) : HasDerivAt g (h x) x := by
    have hg := ((contDiff_nat_iff_iteratedDeriv.mp hG.1).2 (n-3) (by omega) x).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-3+1 = n-2 by omega] at hg
  have hh (x : ℝ) : HasDerivAt h (j x) x := by
    have hh := ((contDiff_nat_iff_iteratedDeriv.mp hG.1).2 (n-2) (by omega) x).hasDerivAt
    rwa [←iteratedDeriv_succ,show n-2+1 = n-1 by omega] at hh
  obtain ⟨hh0,hg0⟩ := centers hn hl hG
  refine (trapezoid ⟨ht.1,ht.2.trans hv.2⟩ hz' hg hh hG.2.2).trans ?_
  unfold limit
  have hp := ht.1
  have ht' := ht.2
  have hv' := hv.1
  gcongr

theorem normalized (hn : 17 ≤ n) (v : ℝ) : limit n v (sigma n) = sigma n*target n v := by
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  unfold limit target
  rw [show n-3=n-2-1 by omega,sigma_prev (by omega),sigma_second (by omega),
    Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat]
  field_simp
  ring

theorem limit_estimate (hn : 17 ≤ n) (hl : 0 ≤ τ) :
    limit n 1 τ ≤ 0.03*(sigma n/n)+0.105*τ := by
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hp' : (0:ℝ) < (n:ℝ)-2 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  have h2 : sigma (n-2) ≤ 0.016*(sigma n/n) := by
    rw [sigma_second (by omega)]
    field_simp
    linarith
  have h3 : sigma (n-3) ≤ 0.001*(sigma n/n) := by
    rw [show n-3=n-2-1 by omega,sigma_prev (by omega),Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_ofNat,div_le_iff₀ (by positivity)]
    linarith only [h2,show 0 ≤ sigma n/n by positivity,
      mul_le_mul_of_nonneg_right hn' (show 0 ≤ sigma n/n by positivity)]
  have he : τ/(4*((n:ℝ)-1)) ≤ 0.016*τ := by rw [div_le_iff₀ (by positivity)]; nlinarith
  have hh : (sigma n/(2*n)+0.173*τ+τ/3)/(4*((n:ℝ)-2)) ≤
      (0.5*(sigma n/n)+0.173*τ+τ/3)/60 := by
    rw [show sigma n/(2*n) = 0.5*(sigma n/n) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  unfold limit
  linarith only [h2,h3,he,hh,hl,show 0 ≤ sigma n/n by positivity]

theorem low (hn : 17 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) : StationaryCap n (n-3) τ := by
  intro F d hf hd hz
  have he := outer hn hl (by norm_num) hf (v := 1) ⟨by norm_num,le_rfl⟩
    ⟨by linarith [hd.1],by linarith [hd.2]⟩ hz
  obtain ⟨G,hg,h⟩ := cap_witness (by omega : n-3+1 < n) hl hu
  refine ⟨G,hg,he.trans ((limit_estimate hn hl).trans ?_)⟩
  have hn' : 17 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hp : 0 < D n (n-3) := by unfold D; positivity
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  have hf' : 1.5/n ≤ D (n-1) (n-3) / D n (n-3) := by
    rw [prev_ratio (by omega) (by omega),Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat]
    have hp' : (0:ℝ) < (n:ℝ)-1 := by linarith
    have hp'' : (0:ℝ) < (n:ℝ)-3 := by linarith
    field_simp
    linarith
  have h1' := (mul_le_mul_of_nonneg_left (third_ratio hn).1 (by positivity : (0:ℝ) ≤ 1.5/n)).trans
    ((le_div_iff₀ hp).mp (hf'.trans h1))
  have h2' := (mul_le_mul_of_nonneg_left (third_ratio hn).1 (by positivity : 0 ≤ τ/sigma n)).trans
    ((le_div_iff₀ hp).mp h2)
  rw [show τ/sigma n * (0.13*sigma n) = 0.13*τ by field_simp] at h2'
  rw [show 1.5/n * (0.13*sigma n) = 0.195*(sigma n/n) by ring] at h1'
  linarith only [h1',h2',hl,show 0 ≤ sigma n/n by positivity]

#print axioms low
end KiwiLean.R411.Third
