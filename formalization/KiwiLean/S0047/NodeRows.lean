import KiwiLean.S0047.PaddedMN

namespace KiwiLean.S0047
open Finset

def nodeValues (v : List ℕ) : List (List ℕ × ℤ) → ℤ
  | [] => 0
  | (u,z)::s => if v=u then z else nodeValues v s

/-- A local certificate lists the entire sparse successor set and values separately; each value
is checked by a previous smaller certificate or the exact hook dimension. -/
theorem mnWithIdentity_node (D : List ℕ → ℤ) (u : List ℕ) (k : ℕ) (c : List ℕ)
    (V : List (List ℕ × ℤ)) (z : ℤ)
    (hvals : ∀ v ∈ sparseLower u (u.sum-k), mnWithIdentity D v c = nodeValues v V)
    (hnum : (∑ v ∈ sparseLower u (u.sum-k), rowRimWeight u v * nodeValues v V) = z) :
    mnWithIdentity D u (k::c) = z := by
  rw [mnWithIdentity,←hnum]
  exact sum_congr rfl fun v hv => by rw [hvals v hv]
end KiwiLean.S0047
