import KiwiLean.R404.ReservoirProductInversion
import KiwiLean.R404.ReservoirGaussianLimit
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Close the exact mean inversion once the two normalized arcs are controlled -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory Complex
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

variable {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (ν : ∀ k, ι k → Measure ℕ) [∀ k i, IsProbabilityMeasure (ν k i)]

def standardizedKernel (c : ∀ k, ι k → ℝ) (s : ℕ → ℝ) (k : ℕ) (u : ℝ) : ℂ :=
  ∏ i, centeredPhaseMean (ν k i) (u/s k) (c k i)

def fullFrequency (s : ℕ → ℝ) (k : ℕ) : Set ℝ :=
  Ioc (-Real.pi*s k) (Real.pi*s k)

def mainFrequency (r : ℕ → ℝ) (k : ℕ) : Set ℝ := Ioc (-(r k)) (r k)

def mainArcReal (c : ∀ k, ι k → ℝ) (s r : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  (mainFrequency r k).indicator fun u => (standardizedKernel ν c s k u).re

def farArcReal (c : ∀ k, ι k → ℝ) (s r : ℕ → ℝ) (k : ℕ) : ℝ → ℝ :=
  (fullFrequency s k \ mainFrequency r k).indicator
    fun u => (standardizedKernel ν c s k u).re

theorem reservoir_scaled_mass_eq_arcs (c : ∀ k, ι k → ℝ) (s r : ℕ → ℝ) (k n : ℕ)
    (hmean : ∑ i,c k i = (n:ℝ)) (hs : 0 < s k) (hr : r k ≤ Real.pi*s k)
    (hint : IntegrableOn (standardizedKernel ν c s k) (fullFrequency s k)) :
    s k * reservoirProductMass (ν k) n =
      ((∫ u, mainArcReal ν c s r k u) + ∫ u, farArcReal ν c s r k u) / (2*Real.pi) := by
  let F := standardizedKernel ν c s k
  let A := mainFrequency r k
  let B := fullFrequency s k
  have hA : MeasurableSet A := measurableSet_Ioc
  have hB : MeasurableSet B := measurableSet_Ioc
  have hsub : A ⊆ B := Ioc_subset_Ioc_left (by linarith) |> fun h => h.trans (Ioc_subset_Ioc_right hr)
  have he := reservoirProduct_inversion_scaled (ν k) (c k) n hmean hs
  have hInterval : -Real.pi*s k ≤ Real.pi*s k := by
    have H := mul_nonneg Real.pi_pos.le hs.le
    linarith
  rw [intervalIntegral.integral_of_le hInterval] at he
  change (s k:ℂ) * (reservoirProductMass (ν k) n:ℂ) =
    (∫ u in B, F u) / ((2*Real.pi:ℝ):ℂ) at he
  have hreal := congrArg Complex.re he
  have hRe : (∫ u in B, F u).re = ∫ u in B, (F u).re :=
    (integral_re hint).symm
  have hnorm : (∫ u in B, (F u).re) =
      (∫ u, mainArcReal ν c s r k u) + ∫ u, farArcReal ν c s r k u := by
    unfold mainArcReal farArcReal
    change _ = (∫ u, A.indicator (fun x => (F x).re) u) +
      (∫ u, (B \ A).indicator (fun x => (F x).re) u)
    rw [integral_indicator hA, integral_indicator (hB.diff hA)]
    have hi : IntegrableOn (fun u => (F u).re) B := hint.re
    rw [setIntegral_sdiff hA hi hsub]
    ring
  rw [div_eq_mul_inv, ← Complex.ofReal_inv] at hreal
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    hRe,hnorm,← div_eq_mul_inv] at hreal
  exact hreal

theorem reservoir_scaled_mass_tendsto
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s r : ℕ → ℝ)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ)) (hs : ∀ k, 0 < s k)
    (hr : ∀ k, r k ≤ Real.pi*s k)
    (hint : ∀ k, IntegrableOn (standardizedKernel ν c s k) (fullFrequency s k))
    (hMain : Tendsto (fun k => ∫ u, mainArcReal ν c s r k u) atTop
      (𝓝 (Real.sqrt (2*Real.pi))))
    (hFar : Tendsto (fun k => ∫ u, farArcReal ν c s r k u) atTop (𝓝 0)) :
    Tendsto (fun k => s k * reservoirProductMass (ν k) (n k)) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi))) := by
  have H := ((hMain.add hFar).div_const (2*Real.pi))
  simp only [add_zero] at H
  exact H.congr' (Eventually.of_forall fun k =>
    (reservoir_scaled_mass_eq_arcs ν c s r k (n k) (hmean k) (hs k) (hr k) (hint k)).symm)

theorem eventually_positive_reservoir_atom
    (c : ∀ k, ι k → ℝ) (n : ℕ → ℕ) (s r : ℕ → ℝ)
    (hmean : ∀ k, ∑ i,c k i = (n k:ℝ)) (hs : ∀ k, 0 < s k)
    (hr : ∀ k, r k ≤ Real.pi*s k)
    (hint : ∀ k, IntegrableOn (standardizedKernel ν c s k) (fullFrequency s k))
    (hMain : Tendsto (fun k => ∫ u, mainArcReal ν c s r k u) atTop
      (𝓝 (Real.sqrt (2*Real.pi))))
    (hFar : Tendsto (fun k => ∫ u, farArcReal ν c s r k u) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, Real.sqrt (2*Real.pi)/(4*Real.pi*s k) ≤ reservoirProductMass (ν k) (n k) := by
  let L : ℝ := Real.sqrt (2*Real.pi)/(2*Real.pi)
  have hL : 0 < L := by dsimp [L]; positivity
  have ht := reservoir_scaled_mass_tendsto ν c n s r hmean hs hr hint hMain hFar
  have H : ∀ᶠ k in atTop, L/2 ≤ s k * reservoirProductMass (ν k) (n k) :=
    ht.eventually (Ici_mem_nhds (by linarith : L/2 < L))
  filter_upwards [H] with k hk
  have hsk := hs k
  apply (div_le_iff₀ (by positivity : 0 < 4*Real.pi*s k)).2
  have h := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 4*Real.pi)
  have he : 4*Real.pi*(L/2) = Real.sqrt (2*Real.pi) := by
    dsimp [L]
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at h
  exact h.trans_eq (by ring)

#print axioms reservoir_scaled_mass_eq_arcs
#print axioms reservoir_scaled_mass_tendsto
#print axioms eventually_positive_reservoir_atom

end KiwiLean.R404
