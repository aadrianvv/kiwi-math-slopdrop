import KiwiLean.R400.FixedCountSharp
import KiwiLean.R400.GoldbergCandidateDilation

/-!
# From Goldberg's literal multiplicity sums to the fixed radius

A sum of one is one indicator. Subtracting a single indicator from a
sum of two gives precisely the same statement for the remainder; the
two points may coincide. We do this on the original unit disk, so the
centered radius and the actual extremal identity are not changed by
any auxiliary dilation.
-/

namespace KiwiLean.R400.GoldbergCountedOrders

open Metric Set FixedExactOrders FixedOppositeCover FixedCountAttainment
open FixedCountSharp GoldbergCandidateDilation
open UpperExtremal

noncomputable section

private theorem slot_one {s : Finset ℂ} {w : ℂ → ℕ} (mass : ∑ z ∈ s, w z = 1) :
    ∃ a ∈ s, ∀ z ∈ s, w z = if z = a then 1 else 0 := by
  obtain ⟨a, ha, hp⟩ : ∃ a ∈ s, w a ≠ 0 := by
    by_contra! h
    exact zero_ne_one ((Finset.sum_eq_zero h).symm.trans mass)
  have cut := Finset.sum_erase_add _ w ha
  have rest : ∑ z ∈ s.erase a, w z = 0 := by omega
  have vanish := Finset.sum_eq_zero_iff_of_nonneg (s := s.erase a) (f := w)
    (fun _ _ => Nat.zero_le _)
  refine ⟨a, ha, ?_⟩
  intro z hz
  split
  · next eq => subst z; omega
  · next ne => exact vanish.mp rest z (Finset.mem_erase.mpr ⟨ne, hz⟩)

private theorem slot_two {s : Finset ℂ} {w : ℂ → ℕ} (mass : ∑ z ∈ s, w z = 2) :
    ∃ b ∈ s, ∃ c ∈ s, ∀ z ∈ s,
      w z = (if z = b then 1 else 0) + (if z = c then 1 else 0) := by
  obtain ⟨b, hb, hp⟩ : ∃ b ∈ s, w b ≠ 0 := by
    by_contra! h
    have := Finset.sum_eq_zero h
    omega
  let v (z : ℂ) := w z - (if z = b then 1 else 0)
  have recov (z : ℂ) : w z = (if z = b then 1 else 0) + v z := by
    unfold v
    split
    · next eq => subst z; omega
    · simp
  have mv : ∑ z ∈ s, v z = 1 := by
    have splitSum := Finset.sum_congr (s₁ := s) (s₂ := s) rfl (fun z _ => recov z)
    rw [mass, Finset.sum_add_distrib, Finset.sum_ite_eq' _ b, ite_eq_left hb] at splitSum
    omega
  obtain ⟨c, hc, last⟩ := slot_one mv
  exact ⟨b, hb, c, hc, fun z hz => (recov z).trans (by rw [last z hz])⟩

private theorem order_at {f : ℂ → ℂ} {s : Finset ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (marks : ∀ z ∈ s, z ∈ unitDisk)
    (mass : 0 < ∑ z ∈ s, (if f z = 0 then analyticOrderNatAt f z else 0)) :
    ∀ z ∈ unitDisk, analyticOrderAt f z =
      ((if f z = 0 then analyticOrderNatAt f z else 0 : ℕ) : ℕ∞) := by
  obtain ⟨a, ha, nz⟩ : ∃ a ∈ s, analyticOrderAt f a ≠ ⊤ := by
    by_contra! all
    have zero : ∑ z ∈ s, (if f z = 0 then analyticOrderNatAt f z else 0) = 0 := by
      exact Finset.sum_eq_zero (fun z hz => by simp [analyticOrderNatAt, all z hz])
    exact mass.ne' zero
  intro z hz
  have finite : analyticOrderAt f z ≠ ⊤ :=
    analytic.analyticOrderAt_ne_top_of_isPreconnected
      (by rw [show unitDisk = ball (0:ℂ) 1 by ext; simp [unitDisk]]
          exact (convex_ball (0:ℂ) 1).isPreconnected) (marks a ha) hz nz
  split
  · exact (Nat.cast_analyticOrderNatAt finite).symm
  · next ne => rw [Nat.cast_zero]; exact (analytic z hz).analyticOrderAt_eq_zero.mpr ne

/-- No additional hypothesis on the arrangement or orders of the
listed points is required. -/
theorem exact_of_sums {f : ℂ → ℂ} {s : Finset ℂ}
    (analytic : AnalyticOnNhd ℂ f unitDisk)
    (marks : ∀ z, z ∈ s ↔ z ∈ unitDisk ∧ (f z = 0 ∨ f z = 1))
    (zeroTotal : ∑ z ∈ s, goldbergZeroMultiplicity f z = 1)
    (oneTotal : ∑ z ∈ s, goldbergOneMultiplicity f z = 2) :
    ∃ a b c, Exact f a b c := by
  obtain ⟨a, ha, zero⟩ := slot_one zeroTotal
  obtain ⟨b, hb, c, hc, one⟩ := slot_two oneTotal
  have inside (z : ℂ) (hz : z ∈ s) := ((marks z).mp hz).1
  have mem (z : ℂ) (hz : z ∈ unitDisk) : z ∈ FixedOppositeRemovableLift.unitDisk := by
    rw [mem_ball, dist_zero_right]; exact hz
  have back (z : ℂ) (hz : z ∈ FixedOppositeRemovableLift.unitDisk) : z ∈ unitDisk := by
    rw [mem_ball, dist_zero_right] at hz; exact hz
  have zOrder := order_at analytic inside
    (by simpa only [goldbergZeroMultiplicity, zeroTotal] using
      (show 0 < ∑ z ∈ s, goldbergZeroMultiplicity f z by omega))
  let g : ℂ → ℂ := fun z => f z - 1
  have ag : AnalyticOnNhd ℂ g unitDisk := fun z hz => (analytic z hz).sub analyticAt_const
  have oOrder := order_at ag inside
    (by simpa only [g, sub_eq_zero, goldbergOneMultiplicity] using
      (show 0 < ∑ z ∈ s, goldbergOneMultiplicity f z by omega))
  refine ⟨a, b, c, fun z hz => analytic _ (back z hz),
    mem _ (inside _ ha), mem _ (inside _ hb), mem _ (inside _ hc), ?_, ?_⟩
  · intro z hz
    by_cases h : z ∈ s
    · have eq : analyticOrderAt f z = ↑(goldbergZeroMultiplicity f z) := zOrder z (back z hz)
      rw [eq, zero z h]
      simp only [slot, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    · have ne : f z ≠ 0 := fun hit => h ((marks z).mpr ⟨back z hz, Or.inl hit⟩)
      have za : z ≠ a := fun e => h (e.symm ▸ ha)
      rw [(analytic z (back z hz)).analyticOrderAt_eq_zero.mpr ne, slot, ite_eq_right za]
  · intro z hz
    change analyticOrderAt g z = _
    by_cases h : z ∈ s
    · have eq : analyticOrderAt g z = ↑(goldbergOneMultiplicity f z) := by
        simpa only [g, sub_eq_zero, goldbergOneMultiplicity] using oOrder z (back z hz)
      rw [eq, one z h, Nat.cast_add]
      simp only [slot, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
    · have ne : g z ≠ 0 := sub_ne_zero.mpr fun hit => h ((marks z).mpr ⟨back z hz, Or.inr hit⟩)
      have zb : z ≠ b := fun e => h (e.symm ▸ hb)
      have zc : z ≠ c := fun e => h (e.symm ▸ hc)
      rw [(ag z (back z hz)).analyticOrderAt_eq_zero.mpr ne, slot, slot, ite_eq_right zb, ite_eq_right zc,
        add_zero]

theorem markedRadius_of_exact {f : ℂ → ℂ} {a b c : ℂ} (d : Exact f a b c) :
    markedRadius f = markMax a b c := by
  have inside {z : ℂ} (hz : z ∈ FixedOppositeRemovableLift.unitDisk) : z ∈ unitDisk := by
    rw [mem_ball, dist_zero_right] at hz; exact hz
  have fa : f a = 0 := by
    apply apply_eq_zero_of_analyticOrderAt_ne_zero
    rw [d.zeros _ d.markA]
    simp [slot]
  have fb : f b = 1 := by
    apply sub_eq_zero.mp
    apply apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun z => f z - 1)
    rw [d.ones _ d.markB]
    simp [slot]
  have fc : f c = 1 := by
    apply sub_eq_zero.mp
    apply apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun z => f z - 1)
    rw [d.ones _ d.markC]
    simp [slot]
  refine le_antisymm ?_ (max_le (norm_le_markedRadius (inside d.markA) (.inl fa))
    (max_le (norm_le_markedRadius (inside d.markB) (.inr fb))
      (norm_le_markedRadius (inside d.markC) (.inr fc))))
  refine csSup_le ⟨‖a‖, a, ⟨inside d.markA, Or.inl fa⟩, rfl⟩ ?_
  rintro _ ⟨z, ⟨hz, mark⟩, rfl⟩
  have inz : z ∈ FixedOppositeRemovableLift.unitDisk := by
    rw [mem_ball, dist_zero_right]; exact hz
  rcases mark with hit | hit
  · by_cases eq : z = a
    · subst z; exact le_max_left _ _
    have ord := d.zeros z inz
    rw [slot, ite_eq_right eq] at ord
    exact ((d.analytic z inz).analyticOrderAt_eq_zero.mp ord hit).elim
  · by_cases eq : z = b
    · subst z; exact (le_max_left _ _).trans (le_max_right _ _)
    by_cases eq' : z = c
    · subst z; exact (le_max_right _ _).trans (le_max_right _ _)
    have ord := d.ones z inz
    rw [slot, slot, ite_eq_right eq, ite_eq_right eq', add_zero] at ord
    exact (((d.analytic z inz).sub analyticAt_const).analyticOrderAt_eq_zero.mp ord
      (sub_eq_zero.mpr hit)).elim

end
end KiwiLean.R400.GoldbergCountedOrders
