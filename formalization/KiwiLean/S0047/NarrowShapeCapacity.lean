import KiwiLean.S0047.NarrowLongTailRanks
/-! Remove the maximum-column capacity hypothesis by inspecting actual row
positions of a narrow diagram. For j=2 the third row is the only exceptional
position and is bounded by the first-three total. -/
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem automatic_capacity (μ:YoungDiagram) {j m:ℕ} (hm:10≤m) (jp:2≤j) (fits:2*j≤m)
    (w:μ.rowLen 0≤m-1) (next:μ.rowLen 1≤m-j)
    (sum4:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1):
    ∀i,residualHeight μ j i≤m-j-1:=by
  intro i
  have C:=Nat.choose_le_choose 2 jp
  have one:1≤j.choose 2:=by exact C
  have m0:=μ.rowLen_anti 0 3 (by decide)
  have m1:=μ.rowLen_anti 1 3 (by decide)
  have m2:=μ.rowLen_anti 2 3 (by decide)
  by_cases e0:i.val=0
  · simp only [residualHeight,hookRemoved,e0,ite_true];omega
  by_cases e1:i.val=1
  · have H:1<j.choose 2+1:=by omega
    simp only [residualHeight,hookRemoved,e1,Nat.one_ne_zero,ite_false,H,ite_true];omega
  by_cases e2:i.val=2
  · have le:=μ.rowLen_anti 1 2 (by decide)
    by_cases large:3≤j
    · have h:3≤j.choose 2:=Nat.choose_le_choose 2 large
      have E:2<j.choose 2+1:=by omega
      simp only [residualHeight,hookRemoved,e2,of_decide_eq_false (by decide:decide (2=0)=false),ite_false,E,ite_true];omega
    · have eq:j=2:=by omega
      have A:=μ.rowLen_anti 0 2 (by decide)
      apply (Nat.sub_le _ _).trans
      rw [e2,eq];omega
  · apply (Nat.sub_le _ _).trans
    have H:=μ.rowLen_anti 3 i.val (by omega)
    omega

theorem overflow_from_height (μ:YoungDiagram) (j t:ℕ) (H:μ.colLen 0≤j.choose 2+j+1):
    (overflow μ j t).card≤j:=by
  let W:=overflow μ j t
  let e:W↪Fin j:=⟨fun i=>⟨i.val.val-(j.choose 2+1),by
    have h: j.choose 2<i.val.val:=(mem_filter.mp i.property).2.1
    have I:=i.val.isLt;omega⟩,by
     intro u v E
     have A:j.choose 2<u.val.val:=(mem_filter.mp u.property).2.1
     have B:j.choose 2<v.val.val:=(mem_filter.mp v.property).2.1
     have G:=congrArg (fun x:Fin j=>x.val) E
     apply Subtype.ext;apply Fin.ext
     change u.val.val-(j.choose 2+1)=v.val.val-(j.choose 2+1) at G;omega⟩
  simpa [W] using Fintype.card_le_of_injective e e.injective

theorem four_short_of_second_bound (μ:YoungDiagram) {j m:ℕ} (jp:2≤j) (fits:j≤m)
    (next:m-j≤μ.rowLen 1) (S:μ.rowLen 0+μ.rowLen 1+μ.rowLen 2+μ.rowLen 3≤2*m-1):
    μ.rowLen 3≤j-1:=by
  have h0:=μ.rowLen_anti 0 1 (by decide)
  have h2:=μ.rowLen_anti 2 3 (by decide)
  omega

#print axioms automatic_capacity
#print axioms overflow_from_height
end
end KiwiLean.S0047.NarrowGate
