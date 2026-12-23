import KiwiLean.S0047.SpectralCertificate
import KiwiLean.S0047.CyclePower
import KiwiLean.S0047.SignedSpecht
import OAI.RepresentationTheory.Saxl.SpechtSubmodule

/-! The finite-class checker is tied to OAI's actual irreducible complex polytabloid modules,
including the correct cycle class for the squared permutation in the twisted character. -/
namespace KiwiLean.S0047
open Module Equiv Finset OAI.Saxl
noncomputable section

theorem cycleRep_realizes {n : ℕ} {u : Multiset ℕ} (hu : u ∈ reducedCycleTypes n) :
    (cycleRep n u).cycleType = u := by
  classical
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hu
  let v := p.parts.filter (2 ≤ ·)
  have hv : v.sum ≤ n := by
    rw [← p.parts_sum]
    have h := congrArg Multiset.sum (Multiset.filter_add_not (2 ≤ ·) p.parts)
    rw [Multiset.sum_add] at h
    change (p.parts.filter (2 ≤ ·)).sum ≤ p.parts.sum
    omega
  have hx : ∃ g : Equiv.Perm (Fin n), g.cycleType = v :=
    (Equiv.Perm.exists_with_cycleType_iff _).mpr ⟨by simpa using hv,
      fun i hi => (Multiset.mem_filter.mp hi).2⟩
  change (cycleRep n v).cycleType = v
  rw [cycleRep, dite_eq_left hx]
  exact Classical.choose_spec hx

def twiceSignedRow (positive : Bool) (x : Multiset ℕ → ℤ) (u : Multiset ℕ) : ℤ :=
  (x u)^2 + (if positive then 1 else -1) * x (u.bind (reducedPowerPiece 2))

/-- The suffix need not be accessed in the target row. The total norm is supplied internally by
the actual irreducibility of the target Specht and the source energy is shared by all targets. -/
theorem signedMultiplicity_pos_of_class_certificate {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool)
    (x y : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (cut : Finset (Multiset ℕ)) (hc : cut ⊆ reducedCycleTypes n)
    (hp : 0 < correlation cut (classSize n) (twiceSignedRow positive x) y)
    (hg : (energy (reducedCycleTypes n) (classSize n) (twiceSignedRow positive x) -
       energy cut (classSize n) (twiceSignedRow positive x)) *
       (n.factorial - energy cut (classSize n) y) <
       (correlation cut (classSize n) (twiceSignedRow positive x) y)^2) :
    0 < signedMultiplicity a t positive := by
  let _ := specht_irreducible t
  apply signed_rank_pos_of_prefix (spechtRep a) (spechtRep t) positive
    (twiceSignedRow positive x) y _ _ cut hc hp hg
  · intro u hu
    have h := hx (cycleRep n u)
    have h2 := hx ((cycleRep n u)^2)
    rw [reducedCycleType_sq,cycleRep_realizes hu] at h2
    rw [cycleRep_realizes hu] at h
    cases positive <;> simp [twiceSignedRow,flipSign,h,h2]
  · intro u hu
    simpa only [cycleRep_realizes hu] using hy (cycleRep n u)

#print axioms signedMultiplicity_pos_of_class_certificate
end
end KiwiLean.S0047
