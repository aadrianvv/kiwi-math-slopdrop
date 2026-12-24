import KiwiLean.S0047.FlipCharacter
import Mathlib.GroupTheory.Perm.Centralizer

/-! The finite signed character formula compressed from n! group elements to one summand per
cycle type, with the exact class-size factor. Fixed points are implicit in the reduced type. -/
namespace KiwiLean.S0047
open Module Equiv Finset
noncomputable section

private def permPart {n : ℕ} (g : Equiv.Perm (Fin n)) : Nat.Partition n :=
  ⟨g.partition.parts, g.partition.parts_pos, by simpa using g.partition.parts_sum⟩

/-- Only cycle lengths at least two are recorded; multiplicities, including of 1, are determined
by the reduced type and total degree. This list is obtained from the partitions, not the group. -/
def reducedCycleTypes (n : ℕ) : Finset (Multiset ℕ) :=
  Finset.univ.image fun p : Nat.Partition n => p.parts.filter (2 ≤ ·)

theorem cycleType_mem {n : ℕ} (g : Equiv.Perm (Fin n)) : g.cycleType ∈ reducedCycleTypes n :=
  Finset.mem_image.mpr ⟨permPart g, Finset.mem_univ _, Equiv.Perm.filter_parts_partition_eq_cycleType⟩

/-- Size of a conjugacy class with the given multiset of nontrivial cycle lengths. -/
def classSize (n : ℕ) (u : Multiset ℕ) : ℕ :=
  if u.sum ≤ n ∧ ∀ x ∈ u, 2 ≤ x then
    n.factorial / ((n-u.sum).factorial * u.prod * ∏ x ∈ u.toFinset, (u.count x).factorial)
  else 0

def cycleRep (n : ℕ) (u : Multiset ℕ) : Equiv.Perm (Fin n) :=
  if h : ∃ g : Equiv.Perm (Fin n), g.cycleType = u then h.choose else 1

private theorem rep_type {n : ℕ} (g : Equiv.Perm (Fin n)) :
    (cycleRep n g.cycleType).cycleType = g.cycleType := by
  classical
  rw [cycleRep, dite_eq_left ⟨g, rfl⟩]
  exact Classical.choose_spec (show ∃ h : Equiv.Perm (Fin n), h.cycleType = g.cycleType from ⟨g, rfl⟩)

theorem sum_by_cycleType {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Equiv.Perm (Fin n) → A) (hf : ∀ g h, IsConj g h → f g = f h) :
    ∑ g, f g = ∑ u ∈ reducedCycleTypes n, classSize n u • f (cycleRep n u) := by
  classical
  calc
    _ = ∑ u ∈ reducedCycleTypes n, ∑ g ∈ (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g.cycleType = u)), f g := by
      exact (Finset.sum_fiberwise_of_maps_to (fun g _ => cycleType_mem g) f).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      calc
        _ = ∑ _g ∈ (Finset.univ.filter (fun g : Equiv.Perm (Fin n) => g.cycleType = u)), f (cycleRep n u) := by
          apply Finset.sum_congr rfl
          intro g hg
          have hx := (Finset.mem_filter.mp hg).2
          subst u
          exact hf _ _ (Equiv.Perm.isConj_iff_cycleType_eq.mpr (rep_type g).symm)
        _ = _ := by rw [Finset.sum_const, Equiv.Perm.card_of_cycleType]; simp [classSize]

private theorem char_eq_of_isConj {k H W : Type*} [Field k] [Group H] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] (ρ : Representation k H W) {g h : H} (e : IsConj g h) :
    ρ.character g = ρ.character h := by
  obtain ⟨s,rfl⟩ := isConj_iff.mp e
  exact (ρ.char_conj g s).symm

/-- An exact degree-n finite-class certificate interface on genuine symmetric-group representations.
The two character evaluations for the source are at g and g²; the class-size factor is still for g. -/
theorem signedSquare_rank_cycle_sum {k V W : Type*} [Field k] [CharZero k] [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {n : ℕ} [Invertible (Nat.card (Equiv.Perm (Fin n)) : k)]
    (ρ : Representation k (Equiv.Perm (Fin n)) V) (τ : Representation k (Equiv.Perm (Fin n)) W)
    (positive : Bool) :
    (finrank k (Representation.IntertwiningMap τ (signedSquare ρ positive).toRepresentation) : k) =
    (n.factorial:k)⁻¹ * ∑ u ∈ reducedCycleTypes n,
      classSize n u • (((2:k)⁻¹ * ((ρ.character (cycleRep n u))^2 + flipSign k positive *
         ρ.character ((cycleRep n u)^2))) * τ.character (cycleRep n u)⁻¹) := by
  rw [signedSquare_intertwining_rank, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  congr 1
  apply sum_by_cycleType
  intro g h e
  have hi : IsConj g⁻¹ h⁻¹ := by
    obtain ⟨u,rfl⟩ := isConj_iff.mp e
    exact isConj_iff.mpr ⟨u, by group⟩
  rw [char_eq_of_isConj ρ e, char_eq_of_isConj ρ (e.pow 2), char_eq_of_isConj τ hi]

#print axioms sum_by_cycleType
#print axioms signedSquare_rank_cycle_sum
end
end KiwiLean.S0047
