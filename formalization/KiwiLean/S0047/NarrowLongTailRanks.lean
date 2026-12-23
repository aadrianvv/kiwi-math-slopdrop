import KiwiLean.S0047.NarrowHookRankLoss
namespace KiwiLean.S0047.NarrowGate
noncomputable section
open Finset
open scoped BigOperators Classical

theorem many_shaved_rows (μ:YoungDiagram) {j t:ℕ} (long:(overflow μ j t).Nonempty):
    (j.choose 2+1)*t≤∑i,min (residualHeight μ j i) t:=by
  obtain ⟨c,hc⟩:=long
  obtain ⟨b,h⟩:j.choose 2<c.val ∧ t<μ.rowLen c.val:=(mem_filter.mp hc).2
  let e:Fin (j.choose 2+1)↪Fin (μ.colLen 0):=
    ⟨fun i=>⟨i.val+1,by have :=c.isLt;have :=i.isLt;omega⟩,by intro i l eq;exact Fin.ext (by have G:=congrArg Fin.val eq;change i.val+1=l.val+1 at G;omega)⟩
  have cap(i:Fin (j.choose 2+1)):min (residualHeight μ j (e i)) t=t:=by
    have H:=μ.rowLen_anti (i.val+1) c.val (by have :=i.isLt;omega)
    have val:(e i).val=i.val+1:=rfl
    have one:hookRemoved μ j (e i)≤1:=by
      unfold hookRemoved;rw [val,ite_eq_right (by omega:i.val+1≠0)];split <;> omega
    apply min_eq_right
    change t≤μ.rowLen (e i).val-hookRemoved μ j (e i);rw [val];omega
  have Y:(∑i∈univ.map e,min (residualHeight μ j i) t)≤∑i,min (residualHeight μ j i) t:=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _=>Nat.zero_le _)
  rw [sum_map] at Y
  simpa [cap] using Y

theorem three_tall_rows (μ:YoungDiagram) {j t k:ℕ} (few:μ.rowLen 3≤t) (bound:∀i,residualHeight μ j i≤k):
    (∑i,residualHeight μ j i)≤(∑i,min (residualHeight μ j i) t)+3*(k-t):=by
  let W:Finset (Fin (μ.colLen 0)):=univ.filter (fun i=>i.val<3)
  have hW:W.card≤3:=by
    let e:W↪Fin 3:=⟨fun i=>⟨i.val.val,(mem_filter.mp i.property).2⟩,by intro i l H;have eq:i.val.val=l.val.val:=congrArg (fun z:Fin 3=>z.val) H;exact Subtype.ext (Fin.ext eq)⟩
    simpa using Fintype.card_le_of_injective e e.injective
  have Y:=ranked_mass_excess (residualHeight μ j) W (t:=t) le_rfl bound (by
    intro i hi;have I:3≤i.val:=by simpa [W] using hi
    exact (Nat.sub_le _ _).trans ((μ.rowLen_anti _ _ I).trans few))
  exact Y.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hW) _)

#print axioms many_shaved_rows
#print axioms three_tall_rows
end
end KiwiLean.S0047.NarrowGate
