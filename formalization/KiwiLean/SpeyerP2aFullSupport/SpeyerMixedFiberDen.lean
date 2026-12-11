module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFiberEdges
public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticNormalize

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable instance levelsFintype (s : FinOrder (n+1)) (x : RealZeroSum n) :
    Fintype (levelsOf s x) := Set.fintypeRange _

noncomputable def localBlockLabels (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (z : Fin (n+1) → ℝ) (k : levelsOf s x) :
    Fin (fiberSpan s x k+1) → ℝ :=
  fun i => z (t (fiberOffsetEquiv s x hs k i).val)

theorem tiedIndices_refine_eq (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) :
    tiedIndices (orderRow t) x = tiedIndices (orderRow s) x := by
  ext i
  simp only [tiedIndices,Finset.mem_filter,Finset.mem_univ,true_and]
  change x.val (t i.castSucc)-x.val (t i.succ)=0 ↔
    x.val (s i.castSucc)-x.val (s i.succ)=0
  rw [refining_values_equal t s x ht hs i.castSucc,refining_values_equal t s x ht hs i.succ]

theorem tiedDen_factor_blocks (s t : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (ht : refinesPoint t x) (z : Fin (n+1) → ℝ) :
    tiedDen t x z = ∏ k : levelsOf s x, adjacentDenom (List.ofFn (localBlockLabels s t x hs z k)) := by
  unfold tiedDen
  rw [tiedIndices_refine_eq s t x hs ht,←(fiberEdgesEquiv s x hs).prod_comp,Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro k _
  rw [adjacentDenom_ofFn]
  apply Finset.prod_congr rfl
  intro i _
  have E := fiberEdge_endpoints s x hs k i
  change z (t (fiberEdge s x k i).succ)-z (t (fiberEdge s x k i).castSucc) =
    z (t (fiberOffsetEquiv s x hs k i.succ).val)-z (t (fiberOffsetEquiv s x hs k i.castSucc).val)
  rw [E.1,E.2]

theorem total_fiber_spans (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    (∑ k : levelsOf s x, fiberSpan s x k) = Fintype.card ↥(tiedIndices (orderRow s) x) := by
  have E := Fintype.card_congr (fiberEdgesEquiv s x hs)
  rw [Fintype.card_sigma] at E
  simpa only [Fintype.card_fin] using E

#print axioms tiedDen_factor_blocks
end KiwiLean.Speyer.Structure.Cells
