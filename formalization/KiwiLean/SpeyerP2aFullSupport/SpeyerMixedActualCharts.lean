module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedAnchorChart
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedVertexChart

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

theorem generic_braid_shift_exists (n : ℕ) :
    ∃ c : RealZeroSum n, ∀ s t : FinOrder (n+1), ∀ x : RealZeroSum n,
      Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
        (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-c))) := by
  obtain ⟨c,hc⟩ := simultaneous_transverse_shift
    (fun q : FinOrder (n+1) × FinOrder (n+1) => orderRow q.1)
    (fun q : FinOrder (n+1) × FinOrder (n+1) => orderRow q.2)
  exact ⟨c,fun s t x => hc (s,t) _ _ x (fun i hi => (Finset.mem_filter.mp hi).2)
    (fun i hi => (Finset.mem_filter.mp hi).2)⟩

noncomputable def pairEdgeLeft (s t : FinOrder (n+1)) : Fin n ⊕ Fin n → Fin (n+1) :=
  Sum.elim (fun i => s i.castSucc) (fun i => t i.castSucc)

noncomputable def pairEdgeRight (s t : FinOrder (n+1)) : Fin n ⊕ Fin n → Fin (n+1) :=
  Sum.elim (fun i => s i.succ) (fun i => t i.succ)

theorem pairRows_eq_diff (s t : FinOrder (n+1)) (i : Fin n ⊕ Fin n) :
    pairRows s t i = diffRow (pairEdgeLeft s t i) (pairEdgeRight s t i) := by cases i <;> rfl

noncomputable def pairVertexChart (s t : FinOrder (n+1)) (c : RealZeroSum n)
    (X : Vertices (pairRows s t) (pairLevels t c))
    (H : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) X.val))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (X.val-c)))) :
    RealZeroSum n ≃ₗ[ℝ] (↥(active (pairRows s t) (pairLevels t c) X.val) → ℝ) :=
  measureChart _ (active_pair_independent s t c X.val H) (fun d hd => X.property.2 d (fun i hi => hd ⟨i,hi⟩))

theorem pairVertexChart_integral (s t : FinOrder (n+1)) (c : RealZeroSum n)
    (X : Vertices (pairRows s t) (pairLevels t c))
    (H : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) X.val))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (X.val-c)))) :
    Function.Bijective (integerRows
      (fun i : ↥(active (pairRows s t) (pairLevels t c) X.val) => pairEdgeLeft s t i.val)
      (fun i => pairEdgeRight s t i.val)) := by
  apply real_rows_to_integer
  have K := (pairVertexChart s t c X H).bijective.comp centerAnchor_bij
  convert K using 1
  funext x i
  change _ = pairRows s t i.val (centerAnchor x)
  rw [pairRows_eq_diff,diffRow_center]

theorem pairVertexChart_card (s t : FinOrder (n+1)) (c : RealZeroSum n)
    (X : Vertices (pairRows s t) (pairLevels t c))
    (H : Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) X.val))
      (tiedSpan (orderRow t) (tiedIndices (orderRow t) (X.val-c)))) :
    Fintype.card ↥(active (pairRows s t) (pairLevels t c) X.val) = n := by
  have E := (pairVertexChart s t c X H).finrank_eq
  have U := (realPrefixChart s).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card] at E
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at U
  exact E.symm.trans U

#print axioms pairVertexChart_integral
#print axioms pairVertexChart_card
end KiwiLean.Speyer.Structure.Cells
