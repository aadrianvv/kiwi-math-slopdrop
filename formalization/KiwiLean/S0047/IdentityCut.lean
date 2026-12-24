import KiwiLean.S0047.ShortSourceCertificate

/-! A single test from the cached source prefix may certify *all* irreducible targets above a
dimension threshold, with no character evaluations at any nonidentity class for those targets. -/
namespace KiwiLean.S0047
open Finset OAI.Saxl
noncomputable section

theorem square_mem_movedCut {n K : ℕ} {u : Multiset ℕ} (h : u ∈ movedCut n K) :
    u.bind (reducedPowerPiece 2) ∈ movedCut n K := by
  obtain ⟨hu,hs⟩ := (mem_movedCut _).mp h
  let g := cycleRep n u
  have he : g.cycleType = u := cycleRep_realizes hu
  rw [←he,←reducedCycleType_sq,mem_movedCut]
  refine ⟨cycleType_mem _,?_⟩
  rw [←he,Equiv.Perm.sum_cycleType] at hs
  rw [Equiv.Perm.sum_cycleType]
  exact (card_le_card (g.support_pow_le 2)).trans hs

theorem shortSourceEnergy_congr {n K : ℕ} (positive : Bool) {x z : Multiset ℕ → ℤ}
    (h : ∀ u ∈ movedCut n K, x u=z u) :
    shortSourceEnergy n K positive x = shortSourceEnergy n K positive z := by
  have he : energy (movedCut n K) (classSize n) x = energy (movedCut n K) (classSize n) z :=
    sum_congr rfl fun u hu => by rw [h u hu]
  have hs : energy (movedCut n K) (classSize n) (twiceSignedRow positive x) =
      energy (movedCut n K) (classSize n) (twiceSignedRow positive z) :=
    sum_congr rfl fun u hu => by simp only [twiceSignedRow,h _ hu,h _ (square_mem_movedCut hu)]
  simp only [shortSourceEnergy,he,hs]

@[simp] theorem classSize_empty (n : ℕ) : classSize n 0 = 1 := by
  simp [classSize]; exact Nat.div_self (Nat.factorial_pos _)

theorem signedMultiplicity_of_dim_floor {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (positive : Bool) (K : ℕ)
    (x y z : Multiset ℕ → ℤ)
    (hx : ∀ g : Equiv.Perm (Fin n), (x g.cycleType : ℂ) = (spechtRep a).character g)
    (hy : ∀ g : Equiv.Perm (Fin n), (y g.cycleType : ℂ) = (spechtRep t).character g)
    (hz : ∀ u ∈ movedCut n K, x u=z u)
    (U d : ℤ) (hU : shortSourceEnergy n K positive z = U) (hu : 0 ≤ U)
    (hp : 0 < twiceSignedRow positive z 0) (hd : 0<d) (hdim : d ≤ y 0)
    (hg : (U - (twiceSignedRow positive z 0)^2) * n.factorial < U * d^2) :
    0 < signedMultiplicity a t positive := by
  have he : (0 : Multiset ℕ) ∈ movedCut n K := by
    simp [mem_movedCut,mem_reducedCycleTypes_iff]
  have hz0 : twiceSignedRow positive x 0 = twiceSignedRow positive z 0 := by
    simp [twiceSignedRow,hz 0 he]
  have hU' := (shortSourceEnergy_congr positive hz).trans hU
  apply signedMultiplicity_pos_of_short_source a t positive K x y hx hy {0}
    (singleton_subset_iff.mpr he)
  · simpa only [correlation,sum_singleton,classSize_empty,Nat.cast_one,one_mul,hz0] using
      mul_pos hp (hd.trans_le hdim)
  · simp only [energy,correlation,sum_singleton,classSize_empty,Nat.cast_one,one_mul,hz0,hU']
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdim 2) hu
    nlinarith only [hg,hh]

#print axioms signedMultiplicity_of_dim_floor
end
end KiwiLean.S0047
