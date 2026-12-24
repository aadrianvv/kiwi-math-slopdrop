module

public import KiwiLean.SpeyerP2bcSupport.FullLossSplit
public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open KiwiLean.Speyer.Structure Matroid Polynomial Set
open scoped Classical Polynomial
variable {E : Type*} [Finite E]

noncomputable def rankTop (M : Matroid E) : ℝ := (actualG M).coeff M.eRank.toNat

theorem top_positive_strict_deficit (M : Matroid E) (hM : CircuitConnected M)
    (_hr : 1 ≤ M.eRank.toNat) (hp : 0 < rankTop M)
    (X : Set E) (hX : X.Nonempty) (hsub : X ⊂ M.E) :
    rankDeficit M M.E < rankDeficit M X := by
  by_contra! h
  have E := Cells.rankTop_zero_of_crowded_proper M hM X hsub hX (by
    change (2*zRank M X-(X.ncard:ℤ)) ≤ (2*zRank M M.E-(M.E.ncard:ℤ)) at h
    omega)
  change 0<Cells.rankTop M at hp
  rw [E] at hp
  exact lt_irrefl _ hp

theorem positive_excess_deficit_strict_all_proper (M : Matroid E) (hM : CircuitConnected M)
    (hr : 1 ≤ M.eRank.toNat) (hp : 0 < rankTop M)
    (he : rankDeficit M M.E < 0) {X : Set E} (hX : X ⊂ M.E) :
    rankDeficit M M.E < rankDeficit M X := by
  by_cases hx : X.Nonempty
  · exact top_positive_strict_deficit M hM hr hp X hx hX
  · rw [not_nonempty_iff_eq_empty.mp hx]
    simpa [rankDeficit,zRank,zCard] using he

#print axioms positive_excess_deficit_strict_all_proper
end KiwiLean.Speyer.Structure.Penultimate
