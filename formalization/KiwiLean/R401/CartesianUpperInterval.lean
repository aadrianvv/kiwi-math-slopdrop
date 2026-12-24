module

public import KiwiLean.R401.CartesianApolar
public import KiwiLean.R401.CartesianColex

@[expose] public section

/-!
# R401 §6: realization of every integer in the upper half of the interval

For h_i=n and n≤s≤F_(i→j)(n), take the explicit trimmed dehomogenized
colex order ideal of cardinality s. Its terms of degree at most i
number exactly n. The Cartesian points give a genuine graded
Artinian apolar quotient with h_i=n and h_j=s over the given field.
No existence of a suitable Hilbert profile is an additional input.
-/

namespace KiwiLean.R401.CartesianUpperInterval

open Module
open CartesianNewton CartesianNewtonRank CartesianApolar CartesianColex
open ApolarAlgebra PencilNecessity

noncomputable section

variable {K : Type*} [Field K]

theorem realized_upper_interval {d i j n s : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (iPos : 0 < i) (before : i < j) (half : 2*j ≤ d)
    (nPos : 0 < n) (ns : n ≤ s) (upper : s ≤ iteratedRaise i (j-i) n) :
    ∃ U : Finset (CartesianNewton.Exponent (Fin (n+1))),
      let top := pointTop K U d
      IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
        ∃ S : GradedSource K (AlgebraOf top) d, S.piece (d+1)=⊥ ∧
          finrank K (S.piece i)=n ∧ finrank K (S.piece j)=s := by
  obtain ⟨U,closed,lowI,size,all⟩ := exists_upper_exponentSet iPos ns upper
  have allJ : ∀ a ∈ U, a.degree ≤ j := by
    intro a ha
    have b := all a ha
    rwa [Nat.add_sub_of_le before.le] at b
  have nonempty : U.Nonempty := Finset.card_pos.mp (by rw [size]; exact nPos.trans_le ns)
  obtain ⟨art,graded,S,above,ranks⟩ :=
    realized_cartesian_hilbert_function good U closed nonempty half allJ
  have lowJ : low U j = U := Finset.filter_true_of_mem allJ
  have lowJsize : (low U j).card = s := by rw [lowJ,size]
  exact ⟨U,art,graded,S,above,(ranks i before.le).trans lowI,(ranks j le_rfl).trans lowJsize⟩

end

end KiwiLean.R401.CartesianUpperInterval
