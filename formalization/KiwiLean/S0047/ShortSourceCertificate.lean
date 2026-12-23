import KiwiLean.S0047.SourceTailCut
import KiwiLean.S0047.SupportCatalogue

/-! A genuine signed-rank test without a full source table.  A degree-n test may stop the
source support at K<n and use a much smaller subset of that prefix for each target. -/
namespace KiwiLean.S0047
open Finset OAI.Saxl
noncomputable section

def shortSourceEnergy (n K : ℕ) (positive : Bool) (x : Multiset ℕ → ℤ) : ℤ :=
  energy (movedCut n K) (classSize n) (twiceSignedRow positive x) +
  2 * ((centralizerAfter n K:ℤ) * (n.factorial - energy (movedCut n K) (classSize n) x) +
    (twistCap n:ℤ) * n.factorial)

theorem signedMultiplicity_pos_of_short_source {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool) (K : ℕ)
    (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (cut : Finset (Multiset ℕ)) (hc : cut ⊆ movedCut n K)
    (hp : 0 < correlation cut (classSize n) (twiceSignedRow positive x) y)
    (hgap : (shortSourceEnergy n K positive x - energy cut (classSize n) (twiceSignedRow positive x)) *
      (n.factorial - energy cut (classSize n) y) <
        (correlation cut (classSize n) (twiceSignedRow positive x) y)^2) :
    0 < signedMultiplicity a t positive := by
  let _ := specht_irreducible a
  let _ := specht_irreducible t
  have em : movedCut n K ⊆ reducedCycleTypes n := fun u hu => ((mem_movedCut _).mp hu).1
  have er : cut ⊆ reducedCycleTypes n := hc.trans em
  have ex := irreducible_integer_energy (spechtRep a) x (fun u hu => by
    simpa only [cycleRep_realizes hu] using hx (cycleRep n u))
  have ey := irreducible_integer_energy (spechtRep t) y (fun u hu => by
    simpa only [cycleRep_realizes hu] using hy (cycleRep n u))
  have h := signed_source_tail_upper x ex positive (movedCut n K) em (centralizerAfter n K) (by
    intro u hu; exact_mod_cast weight_lower_after hu)
  have he : energy (reducedCycleTypes n) (classSize n) (twiceSignedRow positive x) ≤
      shortSourceEnergy n K positive x := by unfold shortSourceEnergy; omega
  have hn : energy cut (classSize n) y ≤ n.factorial := by
    rw [←ey]; apply sum_le_sum_of_subset_of_nonneg er
    intro u _ _; positivity
  apply signedMultiplicity_pos_of_class_certificate a t positive x y hx hy cut er hp
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sub_le_sub_right he _) (sub_nonneg.mpr hn)) hgap

#print axioms signedMultiplicity_pos_of_short_source
end
end KiwiLean.S0047
