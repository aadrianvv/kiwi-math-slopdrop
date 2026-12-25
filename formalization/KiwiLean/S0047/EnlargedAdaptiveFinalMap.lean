import KiwiLean.S0047.EnlargedAdaptiveLedger
import KiwiLean.S0047.EnlargedMediumPack
/-! Interpret actual geometric Hall inequalities as signed occurrences
in the desired, prescribed tableau; no freely chosen band or unspecified
representation-theoretic input remains in this map. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy Shape Shape.ArmPacket Contraction Finset
open scoped BigOperators

lemma actual_palette {m k r:ℕ} (hm:10≤m) (kl:8≤k) (ku:k≤m-2):
    let c:=Demand.palette m k r
    c.length+(m-k-2)%2=2*m-2*k ∧ c.sum+triangle k+r%2=triangle m+r ∧ ∀v∈c,0<v:=by
  let l:=m-k-2
  have E:k+l+2=m:=by dsimp only [l];omega
  have L:=Demand.middle_len k l;have M:=Demand.middle_mass k l
  have recur:triangle m=triangle (k+l)+(k+l+1)+(k+l+2):=by
    rw [←E,show k+l+2=k+l+1+1 by omega,triangle_succ,triangle_succ]
  refine ⟨?_,?_,?_⟩
  · rw [Demand.palette,List.length_append];change (Demand.middle k l).length+4+l%2=2*m-2*k;omega
  · rw [Demand.palette,List.sum_append,Demand.four_sum]
    change (Demand.middle k l).sum+(2*m-1+r-r%2)+triangle k+r%2=triangle m+r;omega
  · intro v h
    rcases List.mem_append.mp h with left|right
    · have X:=Demand.middle_bounds k l v left;omega
    · have X:=Demand.four_bounds right;omega

lemma target_any_split {r h₁ h₂:ℕ} (μ:YoungDiagram) (pre raw back:List ℕ)
    (full:h₁::h₂::(pre++back++raw)=μ.transpose.rowLens) (one:3≤h₁) (two:2≤h₂)
    (xs ys:List ℕ) (E:xs=back++skipColumn raw (paritySkip r)) (F:Fits ys (xs.map (min 4))):
    let top:=(h₁-3)::(h₂-2)::pre;let L:=slots top xs ys
    layout (targetReal (deleted r raw) L)=μ:=by
  let top:=(h₁-3)::(h₂-2)::pre;let L:=slots top xs ys
  have P:L.map Prod.fst=top++xs:=(slot_parts _ _ _ F).1
  have length:2≤L.length:=by have M:=congrArg List.length P;simp only [List.length_map,List.length_append,top,List.length_cons] at M;omega
  have cols:List.ofFn (fun j:Fin L.length=>(L.get j).1)=L.map Prod.fst:=List.ofFn_getElem_eq_map L Prod.fst
  change layout (Fin.cases (deleted r raw) (fun j:Fin L.length=>(L.get j).1+addedReserve j.val))=μ
  rw [front_layout _ _ length,cols,P,E,←original_columns μ,←full]
  apply eq_of_rows;intro i
  by_cases odd:r%2=1
  · cases e:raw with
    | nil=>simp [top,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
        List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]
    | cons h t=>simp [top,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,
        List.countP_cons,List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two];omega
  · simp [top,deleted,paritySkip,skipColumn,odd,restoreBottom,columnShape_rowLen,List.countP_cons,
      List.countP_append,Nat.sub_add_cancel one,Nat.sub_add_cancel two]

theorem signed_of_direct_cuts {m k r h₁ h₂ B:ℕ} (μ:YoungDiagram) (hm:10≤m) (kl:8≤k)
    (ku:k≤m-2) (one:3≤h₁) (two:2≤h₂) (pre raw back ys:List ℕ)
    (full:h₁::h₂::(pre++back++raw)=μ.transpose.rowLens)
    (budget:B+5+deleted r raw=(staircase k).card+r%2) (positive:r%2≤deleted r raw)
    (F:Fits ys ((back++skipColumn raw (paritySkip r)).map (min 4)))
    (mass:ys.sum=r) (cap:∀i∈ys,i≤4)
    (par:r%2=1 ∨ ∀ i : ℕ, 0 < i → ys.count i%2=0)
    (cuts:let ds:=Demand.palette m k r;let top:=(h₁-3)::(h₂-2)::pre
       let xs:=back++skipColumn raw (paritySkip r)
       (∀T:Finset (Fin ds.length),waste xs ys T.card ≤ ∑i∈Tᶜ,ds.get i) ∧
       B+ds.sum=top.sum+(remain xs ys).sum ∧
       ∀T:Finset (Fin ds.length),(∑i∈T,ds.get i)≤((top++remain xs ys).map (min T.card)).sum):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  let top:=(h₁-3)::(h₂-2)::pre;let xs:=back++skipColumn raw (paritySkip r)
  let L:=slots top xs ys;let ds:=Demand.palette m k r
  have E:=target_any_split μ pre raw back full one two xs ys rfl F
  have ⟨A,C,D⟩:=slot_parts top xs ys F
  have twoL:2≤L.length:=by simp [L,slots,top,List.length_zip];omega
  have zero (i:Fin L.length) (hi:i.val<2):(L.get i).2=0:=by
    obtain ⟨i,hi'⟩:=i;change i<2 at hi
    interval_cases i <;>rfl
  have H:=cuts.2.1;rw [←Demand.palette_as_fin] at H
  obtain ⟨V,dem,bound,fill,empty⟩:=Medium.pack_lists ds.get top xs ys cuts.1 H cuts.2.2
  rw [←E]
  apply signed_of_adaptive_allocation hm kl ku L twoL zero (fun i=>D _ (List.get_mem ..)) budget positive _ _ _ V dem bound fill empty
  · rw [C];simp [mass]
  · rw [C];intro i hi
    rcases List.mem_append.mp hi with a|b
    · have H:=List.eq_of_mem_replicate a;omega
    · exact cap _ b
  · rw [C];rcases par with o|p
    · exact Or.inl o
    · right;intro i pos;simpa [List.count_append,List.count_replicate,Ne.symm (Nat.ne_of_gt pos),Nat.ne_of_gt pos] using p i pos

#print axioms signed_of_direct_cuts
end
end KiwiLean.S0047.ColumnLR
