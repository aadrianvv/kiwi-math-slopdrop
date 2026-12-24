import KiwiLean.R404.TriangularClockBoxes
import KiwiLean.R404.TriangularClockDisk

/-!
# Critical arm order and the range of near-critical comparison

This direction requires external comparisons. In particular a sharp
law for alternating arms is not an upper bound for arms in arbitrary
order. We isolate the two comparisons at the origin and use the disk
law only for the critical upper bound; no face coupling is needed for
this part.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

/-- Cyclically unrestricted two-and-two paths versus the alternating
single-hexagon weight. A fixed outer scale change is allowed. -/
structure CriticalOrder (b A : ℝ) : Prop where
  scale : 0 < b
  cost : 0 < A
  compare : ∀ᶠ k : ℕ in atTop, boxMass critical k ≤ A*fourArm (b*(k:ℝ))

/-- The window is measured using the critical box probability itself,
not an a priori sharp power law. Only large integer scales are tested. -/
structure Stability (δ B : ℝ) : Prop where
  width : 0 < δ
  cost : 0 < B
  compare : ∀ᶠ k : ℕ in atTop, ∀ p : Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)| * (k:ℝ)^2 * boxMass critical k ≤ δ →
    boxMass p k ≤ B*boxMass critical k

variable {T : ℝ → Set Site} {C d b A δ B L : ℝ}

theorem CriticalOrder.upper (order : CriticalOrder b A) (disk : DiskInput T C d) :
    ∃ L > 0, ∀ᶠ k : ℕ in atTop, boxMass critical k*(k:ℝ)^(5/4:ℝ) ≤ L := by
  have bp := order.scale
  have pos := disk.positive
  have ap := order.cost
  have lim : Tendsto (fun k : ℕ => b*(k:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos bp).mpr tendsto_natCast_atTop_atTop
  refine ⟨A*((d+1)/b^(5/4:ℝ)),by positivity,?_⟩
  filter_upwards [order.compare,lim.eventually disk.control,lim.eventually
    (eventually_ge_atTop (1:ℝ))] with k cmp ctrl ge
  have ub : fourArm (b*(k:ℝ))*(k:ℝ)^(5/4:ℝ) ≤ (d+1)/b^(5/4:ℝ) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos bp _),fourArm_eq ge,mul_assoc,mul_comm _ (b^_),
      ← Real.mul_rpow bp.le (Nat.cast_nonneg k)]
    exact ctrl.2.2
  exact (mul_le_mul_of_nonneg_right cmp (Real.rpow_nonneg (Nat.cast_nonneg k) _)).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left ub ap.le))

private theorem budget {k : ℕ} (kp : 0 < (k:ℝ)) (lp : 0 < L)
    (bound : boxMass critical k * (k:ℝ)^(5/4:ℝ) ≤ L)
    {p : Icc (0:ℝ) 1} (small : |(p:ℝ)-(critical:ℝ)| * (k:ℝ)^(3/4:ℝ) ≤ δ/L) :
    |(p:ℝ)-(critical:ℝ)| * (k:ℝ)^2 * boxMass critical k ≤ δ := by
  have split : (k:ℝ)^(3/4:ℝ)*(k:ℝ)^(5/4:ℝ) = (k:ℝ)^2 := by
    rw [← Real.rpow_add kp,show (3:ℝ)/4+5/4 = 2 by norm_num]
    norm_num
  calc
    _ = (|(p:ℝ)-(critical:ℝ)| *(k:ℝ)^(3/4:ℝ)) * (boxMass critical k*(k:ℝ)^(5/4:ℝ)) := by
      rw [← split]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by positivity)).trans
      ((le_div_iff₀ lp).mp small)

def Window (E K : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ p : Icc (0:ℝ) 1,
    |(p:ℝ)-(critical:ℝ)| *(k:ℝ)^(3/4:ℝ) ≤ E →
    boxMass p k ≤ K * (k:ℝ)^(-(5/4:ℝ))

theorem Stability.window (stable : Stability δ B) (disk : DiskInput T C d)
    (order : CriticalOrder b A) : ∃ E > 0, ∃ K ≥ 1, Window E K := by
  obtain ⟨L,lp,large⟩ := order.upper disk
  obtain ⟨N,hN⟩ := eventually_atTop.1 (large.and stable.compare)
  let K := max 1 (max (B*L) ((N:ℝ)^(5/4:ℝ)))
  have width := stable.width
  refine ⟨δ/L,div_pos width lp,K,le_max_left _ _,?_⟩
  intro k hk p small
  have kp : 0 < (k:ℝ) := by positivity
  have pos := Real.rpow_pos_of_pos kp (5/4:ℝ)
  rw [Real.rpow_neg kp.le,← div_eq_mul_inv,le_div_iff₀ pos]
  rcases le_total N k with nk|kn
  · obtain ⟨bound,transfer⟩ := hN k nk
    have le := transfer p (budget kp lp bound small)
    calc
      _ ≤ B * boxMass critical k * (k:ℝ)^(5/4:ℝ) := mul_le_mul_of_nonneg_right le pos.le
      _ ≤ B*L := (mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left bound stable.cost.le)
      _ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have ub : boxMass p k ≤ 1 := measureReal_le_one
  calc
    _ ≤ (k:ℝ)^(5/4:ℝ) := mul_le_of_le_one_left pos.le ub
    _ ≤ (N:ℝ)^(5/4:ℝ) := Real.rpow_le_rpow kp.le (by exact_mod_cast kn) (by norm_num)
    _ ≤ K := (le_max_right _ _).trans (le_max_right _ _)

end
end KiwiLean.R404.Triangular.Clock
