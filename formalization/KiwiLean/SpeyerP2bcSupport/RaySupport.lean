module

public import KiwiLean.SpeyerP2bcSupport.ZeroPoint

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Penultimate Matroid Polynomial
open scoped BigOperators Classical

theorem eq_zero_of_only_one_level {n : ℕ} (s : FinOrder (n+1)) (x : RealZeroSum n)
    (h : Fintype.card (levelsOf s x) ≤ 1) : x = 0 := by
  have hsub : Subsingleton (levelsOf s x) := Fintype.card_le_one_iff_subsingleton.mp h
  have E (i : Fin (n+1)) : x.val i = x.val (s 0) := by
    have H := congrArg Subtype.val
      (@Subsingleton.elim _ hsub (levelAt s x (s.symm i)) (levelAt s x 0))
    simpa [levelAt] using H
  have B : (∑ i, x.val i)=0 := x.property
  simp only [E,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at B
  have F : x.val (s 0)=0 := (mul_eq_zero.mp B).resolve_left (by positivity)
  exact Subtype.ext (funext fun i => (E i).trans F)

theorem level_count_eq_of_fiber_sum {n : ℕ} (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) :
    (∑ k : levelsOf s x, fiberSpan s x k) + Fintype.card (levelsOf s x) = n+1 := by
  simpa only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,mul_one,Finset.card_univ]
    using block_card_total s x hs

/-- At a nonzero contributing transverse vertex the quotient side has
exactly two coordinate levels and the basis side has exactly one tied edge. -/
theorem penultimate_ray_support {n : ℕ} (M : Matroid (Fin (n+2))) (hG : M.E = Set.univ)
    (hC : ∀ i, ¬M.IsColoop i) (hr : 2 ≤ M.eRank.toNat)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z)
    (s t : FinOrder (n+2)) (x d : RealZeroSum (n+1))
    (hs : refinesPoint s x) (ht : refinesPoint t (x-d))
    (hV : isCellVertex (pairRows s t) (pairLevels t d) x)
    (hT : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d))))
    (hQ : (∑ u, if refinesPoint u x then penultimateQWeight M u z / tiedDen u x z else 0) ≠ 0)
    (hB : (∑ v, if refinesPoint v (x-d) then
      (basisFactor (orderBasisFlag M v) (z ∘ v)).coeff 1 / tiedDen v (x-d) z else 0) ≠ 0) :
    Fintype.card (levelsOf s x) = 2 ∧
      Fintype.card ↥(tiedIndices (orderRow t) (x-d)) = 1 := by
  have hxs : x ≠ 0 := fun h => hQ (by rw [h]; exact penultimate_zero_at_origin M hG hC hr z hz)
  have hn : 1 < Fintype.card (levelsOf s x) :=
    Nat.lt_of_not_ge (fun h => hxs (eq_zero_of_only_one_level s x h))
  have H := two_fiber_spans_total s t x d hs ht hV hT
  have C := level_count_eq_of_fiber_sum s x hs
  have B : (∑ k : levelsOf t (x-d), fiberSpan t (x-d) k) ≤ 1 := by
    by_contra! h
    exact hB (penultimate_basis_support M hG t (x-d) ht z hz h)
  rw [←total_fiber_spans t (x-d) ht]
  omega

#print axioms penultimate_ray_support
end KiwiLean.Speyer.Structure.Cells
