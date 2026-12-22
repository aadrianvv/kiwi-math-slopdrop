import KiwiLean.S0001.MeetingMix
import KiwiLean.S0001.MeetingDensityDerivative
import KiwiLean.S0001.MeetingShift
import KiwiLean.S0001.CutHeatNash
import KiwiLean.S0001.CutHeatConj
import KiwiLean.S0001.CutHeatStochastic

open scoped BigOperators Matrix
open Matrix Set MeasureTheory
open KiwiLean.S0001.Cut

namespace KiwiLean.S0001

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The nonreversible stationary collision excess for the orthonormalized
    physical generator is nonnegative, continuous, integrable, and has
    integral at most half the reversible hitting-time bound. -/
theorem weighted_gramExcess_bound (p : ι → ℝ) (a h : ι → ι → ℝ) (H : ℝ)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (ha : ∀ i j, 0 ≤ a i j) (hb : balanced a)
    (hH : 0 < H) (h0 : ∀ i j, 0 ≤ h i j) (hh : ∀ i j, h i j ≤ H)
    (hd : ∀ y, dirichlet (symmetricPart a) p (h y) y) :
    Continuous (gramExcess (orthLap p a)) ∧
      (∀ t, 0 ≤ gramExcess (orthLap p a) t) ∧
      IntegrableOn (gramExcess (orthLap p a)) (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), gramExcess (orthLap p a) t) ≤ H/2 := by
  have hsym : ∀ i j, symmetricPart a i j = symmetricPart a j i := by
    intro i j
    unfold symmetricPart
    ring
  have hpos : ∀ i j, 0 ≤ symmetricPart a i j := by
    intro i j
    unfold symmetricPart
    exact div_nonneg (add_nonneg (ha i j) (ha j i)) (by norm_num)
  have hJ := constantProjection_idempotent p (fun i => (hp i).le) hs
  have hJs := constantProjection_transpose p
  have htraceJ := constantProjection_trace p (fun i => (hp i).le) hs
  have hDJ := orthLap_projection_zero p a hp
  have hJD := projection_orthLap_zero p a hp hb
  have hPD := shifted_lap_posDef p (symmetricPart a) h hp hpos hsym hs H h0 hh hd
  have hinv := shifted_lap_inv p (symmetricPart a) h hp hsym hs hd
  have htr : trace (orthGreen p h) ≤ H := by
    rw [orthGreen_trace p h (fun i => (hp i).le)]
    exact sum_green_trace_bound p h H (fun i => (hp i).le) hs h0 hh (fun y => (hd y).1)
  obtain ⟨hint,hbound⟩ := gramExcess_integral_le (orthLap p (symmetricPart a))
    (orthLap p a) (constantProjection p) (orthGreen p h) (orthLap_symmPart p a hb)
    hJ hJs htraceJ hDJ hJD hPD hinv H hH htr
  exact ⟨gramExcess_continuous _, (fun t => gramExcess_nonneg _ _ t hJ hJs htraceJ hDJ), hint, by linarith⟩

/-- Uniform arbitrary-start TV mixing at four times the reversible hitting
    bound. Uses the pointwise Green inequality (strong enough to bypass the
    reversible heat kernel Nash proof), actual matrix exponential
    dissipation, and finite weighted Poincaré. The remaining mass and
    positivity hypotheses are simply the stochasticity of the physical heat
    kernel (proved independently by uniformization). -/
theorem weighted_heat_tv_bound (p : ι → ℝ) (a h : ι → ι → ℝ) (H : ℝ) (i : ι)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (ha : ∀ i j, 0 ≤ a i j) (hb : balanced a)
    (hH : 0 < H) (h0 : ∀ i j, 0 ≤ h i j) (hh : ∀ i j, h i j ≤ H)
    (hd : ∀ y, dirichlet (symmetricPart a) p (h y) y)
    (hpf0 : ∀ t ≥ 0, ∀ j, 0 ≤ heatDensity p a i t j)
    (hpf1 : ∀ t ≥ 0, ∑ j, p j * heatDensity p a i t j = 1) :
    totalVariation (fun j => heat (rateLap p a) (4*H) i j) p < 1/8 := by
  let c := symmetricPart a
  let f : ℝ → ι → ℝ := heatDensity p a i
  let v : ℝ → ℝ := fun t => ∑ j, p j * (f t j)^2
  let d : ℝ → ℝ := fun t => -2 * bilinear c (f t) (f t)
  have hsym : ∀ i j, c i j = c j i := by
    intro i j
    unfold c symmetricPart
    ring
  have hpos : ∀ i j, 0 ≤ c i j := by
    intro i j
    unfold c symmetricPart
    exact div_nonneg (add_nonneg (ha i j) (ha j i)) (by norm_num)
  have hid : (fun t => heatGram (orthLap p a) t i i / p i) = v := by
    funext t
    rw [heatGram, heat_transpose, density_row_norm p a hp i t]
    change p i * v t / p i = v t
    field_simp [ne_of_gt (hp i)]
  have hder : ∀ t, HasDerivAt v (d t) t := by
    intro t
    have h := heat_density_variance_deriv (orthLap p a) (orthLap p c) i (p i) (orthLap_symmPart p a hb) t
    rw [hid, density_row_energy p a c hp i t] at h
    have he : -2 * (p i * bilinear c (f t) (f t)) / p i = d t := by
      unfold d
      field_simp [ne_of_gt (hp i)]
    rwa [he] at h
  have hant : Antitone v := by
    apply antitone_of_deriv_nonpos (fun t => (hder t).differentiableAt)
    intro t
    rw [(hder t).deriv]
    have he := bilinear_nonnegative c hpos hsym (f t)
    dsimp [d]
    linarith
  have hric : ∀ t ∈ Icc 0 H, 4 ≤ v t → d t ≤ -(v t)^2/(4*H) := by
    intro t ht hv
    have h := density_nash_large c p h hpos hsym (fun j => (hp j).le) hs H hH h0 hh hd
      (f t) (hpf0 t ht.1) (hpf1 t ht.1) hv
    have h' : -(v t)^2/H ≤ -(v t)^2/(4*H) := by
      have he : -(v t)^2/H = (-4)*(v t)^2/(4*H) := by field_simp [ne_of_gt hH]
      rw [he]
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (v t)]
    exact h.trans h'
  have hsm := reciprocal_smoothing H v d hH (fun t _ => hder t) (hant.antitoneOn (Icc 0 H)) hric
  let w : ℝ → ℝ := fun t => v t - 1
  have hcenter : ∀ t ≥ 0, ∑ j, p j * (f t j - 1)^2 = w t := by
    intro t ht
    have heq : (∑ j, p j * (f t j - 1)^2) =
        (∑ j, p j * (f t j)^2) - 2 * ∑ j, p j * f t j + ∑ j, p j := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq, hpf1 t ht, hs]
    change v t - 2*1+1 = w t
    dsimp [w]
    ring
  have hgap : ∀ t ∈ Icc H (4*H), d t ≤ -2 * w t/H := by
    intro t ht
    have ht0 : 0 ≤ t := hH.le.trans ht.1
    have hmean : ∑ j, p j * (f t j-1) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, hs]
      change (∑ j, p j * heatDensity p a i t j) - 1 = 0
      rw [hpf1 t ht0, sub_self]
    have hP := green_poincare c p h hpos hsym (fun j => (hp j).le) hs H h0 hh hd
      (fun j => f t j-1) hmean
    rw [hcenter t ht0, bilinear_shift_energy c hsym (f t) 1] at hP
    apply (le_div_iff₀ hH).2
    dsimp [d]
    nlinarith
  have hdecay := gap_decay H H (4*H) w d hH (by linarith)
    (fun t _ => (hder t).sub_const 1) hgap
  have he : -2*(4*H-H)/H = -6 := by field_simp [ne_of_gt hH]; ring
  rw [he] at hdecay
  have hvar : ∑ j, p j * (f (4*H) j - 1)^2 ≤ 3 * Real.exp (-6) := by
    rw [hcenter (4*H) (by linarith)]
    exact hdecay.trans (mul_le_mul_of_nonneg_right (by dsimp [w]; linarith) (Real.exp_pos _).le)
  have hTV := density_tv_lt_one_eighth p (f (4*H)) (fun j => (hp j).le) hs hvar
  have hprob : (fun j => p j * f (4*H) j) = fun j => heat (rateLap p a) (4*H) i j := by
    funext j
    unfold f heatDensity
    field_simp [ne_of_gt (hp j)]
  rwa [hprob] at hTV

/-- The actual weighted finite-state heat kernel has the previous mixing
    estimate, with positivity and mass preservation discharged by checked
    uniformization. -/
theorem weighted_heat_tv_bound_unconditional (p : ι → ℝ) (a h : ι → ι → ℝ) (H : ℝ) (i : ι)
    (hp : ∀ i, 0 < p i) (hs : ∑ i, p i = 1)
    (ha : ∀ i j, 0 ≤ a i j) (hb : balanced a)
    (hH : 0 < H) (h0 : ∀ i j, 0 ≤ h i j) (hh : ∀ i j, h i j ≤ H)
    (hd : ∀ y, dirichlet (symmetricPart a) p (h y) y) :
    totalVariation (fun j => heat (rateLap p a) (4*H) i j) p < 1/8 := by
  apply weighted_heat_tv_bound p a h H i hp hs ha hb hH h0 hh hd
  · intro t ht
    exact (heatDensity_nonneg_mass p a hp ha hb t ht i).1
  · intro t ht
    exact (heatDensity_nonneg_mass p a hp ha hb t ht i).2

end KiwiLean.S0001
