import KiwiLean.S0001.CutHeatProduct
import KiwiLean.S0001.KernelMix

/-! Pair uniformization, exact clock scaling, and the final reduction from
actual single-chain mixing plus stationary killed-kernel success to the
mean-meeting bound. -/
open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Matrix NormedSpace Finset
noncomputable section
namespace KiwiLean.S0001.Cut

variable {V : Type*} [Fintype V] [DecidableEq V]

def pairUniform (w : V → ℝ) (a : V → V → ℝ) (r : ℝ) : V × V → V × V → ℝ :=
  Uniformization.transition (pairFlow w a) (pairMass w) r

def pairDirichlet (w : V → ℝ) (a : V → V → ℝ) (h : V × V → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧ (∀ x, x.1 = x.2 → h x = 0) ∧
  ∀ x, x.1 ≠ x.2 → (∑ z, pairFlow w a x z * (h x - h z)) = pairMass w x

lemma pair_clock_exists (w : V → ℝ) (a : V → V → ℝ) (hw : ∀ x, 0 < w x)
    (ha : ∀ x z, 0 ≤ a x z) :
    ∃ r : ℝ, 0 < r ∧
      (∀ x, ∑ z, a x z ≤ r * w x) ∧
      (∀ x, ∑ z, pairFlow w a x z ≤ r * pairMass w x) := by
  obtain ⟨r, hr, hcap⟩ := uniformization_exists_rate a w ha hw
  obtain ⟨s, hs, hcap'⟩ := uniformization_exists_rate (pairFlow w a) (pairMass w)
    (pairFlow_nonneg w a (fun x ↦ (hw x).le) ha) (pairMass_pos w hw)
  refine ⟨r+s, add_pos hr hs, ?_, ?_⟩
  · intro x
    exact (hcap x).trans (mul_le_mul_of_nonneg_right (by linarith) (hw x).le)
  · intro x
    exact (hcap' x).trans (mul_le_mul_of_nonneg_right (by linarith) (pairMass_pos w hw x).le)

lemma pairUniform_stochastic (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a)
    (r : ℝ) (hr : 0 < r) (hcap : ∀ x, ∑ z, pairFlow w a x z ≤ r * pairMass w x) :
    (∀ x z, 0 ≤ pairUniform w a r x z) ∧ (∀ x, ∑ z, pairUniform w a r x z = 1) ∧
      (∀ z, ∑ x, pairMass w x * pairUniform w a r x z = pairMass w z) := by
  exact ⟨Uniformization.transition_nonnegative _ _ r
      (pairFlow_nonneg w a (fun x ↦ (hw x).le) ha) (pairMass_pos w hw) hr hcap,
    Uniformization.transition_row_sum _ _ r,
    uniformization_stationary _ _ r (pairMass_pos w hw) hr (pairFlow_balanced w a hb)⟩

lemma pair_uniformized_kernel (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (r : ℝ) (hr : 0 < r) (t : ℝ) :
    KernelCompare.kernel (Matrix.of (pairUniform w a r)) (r*t) =
      heat (rateLap (pairMass w) (pairFlow w a)) t := by
  exact (heat_uniformized _ _ (pairMass_pos w hw) r hr t).symm

lemma pair_weighted_solution (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z)
    (hi : PathIrreducible (fun x z ↦ a x z / w x)) (y : V) :
    ∃ h : V × V → ℝ, pairDirichlet w a h := by
  let q := fun x z ↦ a x z / w x
  have hq : ∀ x z, 0 ≤ q x z := fun x z ↦ div_nonneg (ha x z) (hw x).le
  obtain ⟨h, ⟨h0, hb, heq⟩, _⟩ := PairHitting.pair_hitting_solution q hq hi y
  refine ⟨h, h0, hb, ?_⟩
  intro x hx
  rw [pairFlow_jump w a hw]
  unfold jumpFlow
  change (∑ z, pairMass w x * PairHitting.pairRates q x z * (h x - h z)) = pairMass w x
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [heq x hx, mul_one]

lemma pair_scaled_first_step (w : V → ℝ) (a : V → V → ℝ) (h : V × V → ℝ)
    (hw : ∀ x, 0 < w x) (hd : pairDirichlet w a h) (r : ℝ) (hr : 0 < r) :
    let g : V × V → ℝ := fun x ↦ r * h x
    g = SetSeries.alive PairHitting.diagonal +
      SetSeries.step (pairUniform w a r) PairHitting.diagonal g := by
  obtain ⟨_, hb, heq⟩ := hd
  funext x
  by_cases hx : x ∈ PairHitting.diagonal
  · simp [SetSeries.alive, SetSeries.step_apply, hx, hb x ((PairHitting.mem_diagonal x).1 hx)]
  · have hnx : x.1 ≠ x.2 := fun he ↦ hx ((PairHitting.mem_diagonal x).2 he)
    simp only [SetSeries.alive, SetSeries.step_apply, hx, ite_false, Pi.add_apply]
    unfold pairUniform
    rw [Uniformization.row_action (pairFlow w a) (pairMass w) h r x hr.ne'
      (pairMass_pos w hw x).ne', heq x hnx, div_self (pairMass_pos w hw x).ne']
    ring

lemma pair_uniformized_series (w : V → ℝ) (a : V → V → ℝ) (h : V × V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z)
    (hd : pairDirichlet w a h) (r : ℝ) (hr : 0 < r)
    (hcap : ∀ x, ∑ z, pairFlow w a x z ≤ r * pairMass w x) (x : V × V) :
    HasSum (fun n ↦ HittingSeries.evolve
      (SetSeries.step (pairUniform w a r) PairHitting.diagonal)
      n (SetSeries.alive PairHitting.diagonal) x / r) (h x) := by
  exact SetUniformization.uniformization_hitting_series (pairFlow w a) (pairMass w) h r
    PairHitting.diagonal (pairFlow_nonneg w a (fun x ↦ (hw x).le) ha) (pairMass_pos w hw) hr hcap
    hd.1 (fun y hy ↦ hd.2.1 y ((PairHitting.mem_diagonal y).1 hy))
    (fun y hy ↦ hd.2.2 y (fun he ↦ hy ((PairHitting.mem_diagonal y).2 he))) x

/-- Two independent marginal laws both within 1/8 of stationarity give the
    required 1/4 pair-kernel total variation bound, with exact clock units. -/
theorem pair_uniformized_mix (w : V → ℝ) (a : V → V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a) (hsum : ∑ x, w x = 1)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 ≤ t)
    (hmix : ∀ x, totalVariation (fun z ↦ heat (rateLap w a) t x z) w ≤ 1/8) (x : V × V) :
    totalVariation (fun z ↦ KernelCompare.kernel (Matrix.of (pairUniform w a r)) (r*t) x z)
      (pairMass w) ≤ 1/4 := by
  rw [pair_uniformized_kernel w a hw r hr t]
  simp_rw [independent_pair_heat_entry w a hw t]
  obtain ⟨h0, hrow, _⟩ := physical_heat_stochastic w a hw ha hb t ht
  change totalVariation
    (fun z : V × V ↦ heat (rateLap w a) t x.1 z.1 * heat (rateLap w a) t x.2 z.2)
    (fun z ↦ w z.1 * w z.2) ≤ 1/4
  have hh := product_tv_le
    (fun z ↦ heat (rateLap w a) t x.1 z) (fun z ↦ heat (rateLap w a) t x.2 z) w w
    (h0 x.2) (fun z ↦ (hw z).le) (hrow x.2) hsum
  linarith [hmix x.1, hmix x.2]

/-- Final pair hitting comparison: exact clock scaling from physical times
    4H_s (mixing) and H_s (stationary meeting block). Only these two proved
    analytic estimates are inputs. -/
theorem pair_mean_le_of_mix_success (w : V → ℝ) (a : V → V → ℝ) (h : V × V → ℝ)
    (hw : ∀ x, 0 < w x) (ha : ∀ x z, 0 ≤ a x z) (hb : balanced a) (hsum : ∑ x, w x = 1)
    (hd : pairDirichlet w a h)
    (r : ℝ) (hr : 0 < r) (hcap : ∀ x, ∑ z, pairFlow w a x z ≤ r * pairMass w x)
    (H : ℝ) (hH : 0 < H)
    (hmix : ∀ x, totalVariation (fun z ↦ heat (rateLap w a) (4*H) x z) w ≤ 1/8)
    (hstation : (∑ x, pairMass w x *
      (KernelCompare.kernel (UniformizedSemigroup.killedMatrix (pairUniform w a r) PairHitting.diagonal)
        (r*H) *ᵥ SetSeries.alive PairHitting.diagonal) x) ≤ 1/2) :
    ∀ x, h x ≤ 20 * H := by
  let P := pairUniform w a r
  let g : V × V → ℝ := fun x ↦ r * h x
  let s : ℝ≥0 := ⟨r*(4*H), by positivity⟩
  let t : ℝ≥0 := ⟨r*H, by positivity⟩
  obtain ⟨hp0, hprow, hpstat⟩ := pairUniform_stochastic w a hw ha hb r hr hcap
  have hmixP : ∀ x, totalVariation (fun z ↦ KernelCompare.kernel (Matrix.of P) s x z) (pairMass w) ≤ 1/4 :=
    pair_uniformized_mix w a hw ha hb hsum r hr (4*H) (by positivity) hmix
  have hbd : ∀ x ∈ PairHitting.diagonal, g x = 0 := by
    intro x hx
    simp [g, hd.2.1 x ((PairHitting.mem_diagonal x).1 hx)]
  have heq : g = SetSeries.alive PairHitting.diagonal + SetSeries.step P PairHitting.diagonal g :=
    pair_scaled_first_step w a h hw hd r hr
  have hcalc := KernelMix.mean_bound_of_stationary_success P PairHitting.diagonal (pairMass w) g
    hp0 hprow (pairMass_sum w hsum) hpstat (fun x ↦ mul_nonneg hr.le (hd.1 x)) hbd heq
    s t hmixP hstation
  intro x
  have hh := hcalc x
  change r*h x ≤ 4*(r*(4*H)+r*H) at hh
  apply le_of_mul_le_mul_left _ hr
  linarith

end KiwiLean.S0001.Cut
#print axioms KiwiLean.S0001.Cut.pair_uniformized_series
#print axioms KiwiLean.S0001.Cut.pair_mean_le_of_mix_success
