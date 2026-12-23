import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic

/-! Explicit cycle class of every positive power of a symmetric-group element. This allows the
twisted character in the signed square to be evaluated on the correct class without constructing
a permutation or enumerating its group. Fixed points are implicit in the reduced cycle type. -/
namespace KiwiLean.S0047
open Equiv.Perm Finset
noncomputable section

def reducedPowerPiece (r m : ℕ) : Multiset ℕ :=
  if m ∣ r then 0 else Multiset.replicate (m.gcd r) (m / m.gcd r)

private theorem cycle_factor_power_order {α : Type*} [Fintype α] [DecidableEq α]
    {f h : Equiv.Perm α} (hf : f.IsCycle) (r : ℕ) (hh : h ∈ (f^r).cycleFactorsFinset) :
    orderOf h = orderOf (f^r) := by
  classical
  have hc := (mem_cycleFactorsFinset_iff.mp hh).1
  obtain ⟨x,hx⟩ := hc.nonempty_support
  have e : h = (f^r).cycleOf x := ((f^r).eq_cycleOf_of_mem_cycleFactorsFinset_iff h hh x).mpr hx
  have hx1 : h x ≠ x := mem_support.mp hx
  have hx2 : (f^r) x ≠ x := by rwa [← (mem_cycleFactorsFinset_iff.mp hh).2 x hx]
  have hx0 : f x ≠ x := fun z => hx2 (pow_apply_eq_self_of_apply_eq_self z _)
  have he (k : ℕ) : h^k = 1 ↔ (f^r)^k = 1 := by
    rw [hc.pow_eq_one_iff' hx1, ← pow_mul, hf.pow_eq_one_iff' hx0, pow_mul, e,
      cycleOf_pow_apply_self]
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((he _).mpr (pow_orderOf_eq_one _))
  · exact orderOf_dvd_iff_pow_eq_one.mpr ((he _).mp (pow_orderOf_eq_one _))

private theorem cycle_power_single {α : Type*} [Fintype α] [DecidableEq α]
    {f : Equiv.Perm α} (hf : f.IsCycle) {r : ℕ} (hr : 0 < r) :
    (f^r).cycleType = reducedPowerPiece r f.support.card := by
  classical
  rw [← hf.orderOf]
  by_cases hd : orderOf f ∣ r
  · rw [reducedPowerPiece, ite_eq_left hd, orderOf_dvd_iff_pow_eq_one.mp hd, cycleType_one]
  rw [reducedPowerPiece, ite_eq_right hd]
  let d := orderOf (f^r)
  have dpos : 0 < d := orderOf_pos _
  have hn : (f^r).cycleType = Multiset.replicate (f^r).cycleType.card d := by
    apply Multiset.eq_replicate_card.mpr
    intro b hb
    rw [cycleType_def, Multiset.mem_map] at hb
    obtain ⟨c,hc,rfl⟩ := hb
    have hc' : c ∈ (f^r).cycleFactorsFinset := hc
    exact ((mem_cycleFactorsFinset_iff.mp hc').1.orderOf).symm.trans (cycle_factor_power_order hf r hc')
  have hs : (f^r).cycleType.sum = orderOf f := by
    rw [sum_cycleType, hf.support_pow_eq_iff.mpr hd, hf.orderOf]
  have hcount : (f^r).cycleType.card * d = orderOf f := by
    calc _ = (Multiset.replicate (f^r).cycleType.card d).sum := by simp
         _ = _ := (congrArg Multiset.sum hn).symm.trans hs
  have hd' : d = orderOf f / (orderOf f).gcd r := orderOf_pow' _ hr.ne'
  have he : (f^r).cycleType.card = (orderOf f).gcd r := by
    apply Nat.eq_of_mul_eq_mul_right dpos
    rw [hcount, hd', mul_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  rw [← hd', ← he]
  exact hn

/-- Formula for the entire (reduced) cycle type of g^r. -/
theorem reducedCycleType_pow {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) {r : ℕ} (hr : 0 < r) :
    (g^r).cycleType = g.cycleType.bind (reducedPowerPiece r) := by
  classical
  induction g using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles g hg => simpa [hg.cycleType] using cycle_power_single hg hr
  | induction_disjoint g h d _ hg hh =>
    rw [d.commute.mul_pow, (d.pow_disjoint_pow r r).cycleType_mul, hg, hh, d.cycleType_mul,
      Multiset.add_bind]

/-- In particular, odd cycles remain, even cycles split in two and transpositions become fixed
points. The latter are implicit in this encoding. -/
theorem reducedCycleType_sq {α : Type*} [Fintype α] [DecidableEq α] (g : Equiv.Perm α) :
    (g^2).cycleType = g.cycleType.bind (reducedPowerPiece 2) := reducedCycleType_pow g (by decide)

#print axioms reducedCycleType_pow
#print axioms reducedCycleType_sq
end
end KiwiLean.S0047
