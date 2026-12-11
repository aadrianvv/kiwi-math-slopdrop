module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFiberIntervals

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def fiberEdge (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x)
    (i : Fin (fiberSpan s x k)) : Fin n := by
  have K := (fiberHi s x k).isLt
  have I := i.isLt
  unfold fiberSpan at I
  exact ⟨(fiberLo s x k).val+i.val,by omega⟩

theorem fiberEdge_endpoints (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (k : levelsOf s x) (i : Fin (fiberSpan s x k)) :
    (fiberOffsetEquiv s x hs k i.castSucc).val = (fiberEdge s x k i).castSucc ∧
    (fiberOffsetEquiv s x hs k i.succ).val = (fiberEdge s x k i).succ := by
  exact ⟨Fin.ext rfl,Fin.ext (Nat.add_assoc _ _ _).symm⟩

theorem edge_mem_tied (s : FinOrder (n+1)) (x : RealZeroSum n)
    (hs : refinesPoint s x) (k : levelsOf s x) (i : Fin (fiberSpan s x k)) :
    fiberEdge s x k i ∈ tiedIndices (orderRow s) x := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  let e := fiberOffsetEquiv s x hs k
  have E := fiberEdge_endpoints s x hs k i
  have H := (e i.castSucc).property.trans (e i.succ).property.symm
  rw [E.1,E.2] at H
  exact sub_eq_zero.mpr (congrArg Subtype.val H)

theorem tied_edge_level (s : FinOrder (n+1)) (x : RealZeroSum n)
    (i : ↥(tiedIndices (orderRow s) x)) :
    levelAt s x i.val.castSucc=levelAt s x i.val.succ :=
  Subtype.ext (sub_eq_zero.mp (Finset.mem_filter.mp i.property).2)

noncomputable def fiberEdgesEquiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    (Σ k : levelsOf s x, Fin (fiberSpan s x k)) ≃ ↥(tiedIndices (orderRow s) x) := by
  let f (z : Σ k : levelsOf s x, Fin (fiberSpan s x k)) : ↥(tiedIndices (orderRow s) x) :=
    ⟨fiberEdge s x z.1 z.2,edge_mem_tied s x hs z.1 z.2⟩
  have H (k) (i : Fin (fiberSpan s x k)) :
      levelAt s x (f ⟨k,i⟩).val.castSucc = k := by
    change levelAt s x (fiberEdge s x k i).castSucc = _
    rw [←(fiberEdge_endpoints s x hs k i).1]
    exact (fiberOffsetEquiv s x hs k i.castSucc).property
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨k,i⟩ ⟨l,j⟩ E
    have Hk : k=l := (H k i).symm.trans ((congrArg (fun y : ↥(tiedIndices (orderRow s) x) =>
      levelAt s x y.val.castSucc) E).trans (H l j))
    subst l
    have h := congrArg (fun z : ↥(tiedIndices (orderRow s) x) => z.val.val) E
    change (fiberLo s x k).val+i.val = (fiberLo s x k).val+j.val at h
    obtain rfl : i=j := Fin.ext (Nat.add_left_cancel h)
    rfl
  · intro i
    let k := levelAt s x i.val.castSucc
    have H₁ := (fiber_interval s x hs k i.val.castSucc).mp rfl
    have H₂ := (fiber_interval s x hs k i.val.succ).mp (tied_edge_level s x i).symm
    have h₁ : (fiberLo s x k).val ≤ i.val.val := H₁.1
    have h₂ : i.val.val+1 ≤ (fiberHi s x k).val := H₂.2
    let j : Fin (fiberSpan s x k) := ⟨i.val.val-(fiberLo s x k).val,by unfold fiberSpan; omega⟩
    refine ⟨⟨k,j⟩,Subtype.ext (Fin.ext ?_)⟩
    change (fiberLo s x k).val + (i.val.val-(fiberLo s x k).val) = i.val.val
    omega

#print axioms fiberEdgesEquiv
end KiwiLean.Speyer.Structure.Cells
