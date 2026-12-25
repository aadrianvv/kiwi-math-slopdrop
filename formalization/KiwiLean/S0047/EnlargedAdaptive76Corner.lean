import KiwiLean.S0047.EnlargedAdaptiveFinalMap
import KiwiLean.S0047.EnlargedAdaptiveFiveLoads
import KiwiLean.S0047.EnlargedAdaptiveNumericRead
import KiwiLean.S0047.EnlargedAdaptiveClippedArea
/-! The last m=11 arithmetic corner has three columns at least eight,
followed by columns at most seven. Use the actual five-unit short load;
no conditional bound on a choice of short cells is assumed. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail ShortTail.Greedy ColumnLR Shape Finset
open scoped BigOperators
private abbrev colors76:=Demand.palette 11 8 5
private theorem color_count:colors76.length=5:=by decide
private theorem color_sum:colors76.sum=34:=by decide
private theorem color_floor:∀i:Fin colors76.length,6≤colors76.get i:=by decide
private theorem color_price (j:ℕ) (u:j≤5):prefixBound colors76 j≤3*j+concentrated 7 j 39:=by
  interval_cases j <;>decide

theorem corner76_actual {a b c:ℕ} (μ:YoungDiagram) (raw:List ℕ)
    (orig:a::b::c::raw=μ.transpose.rowLens) (A:8≤a) (B:8≤b) (C:8≤c)
    (head:a+b+c≤25) (cap:∀x∈raw,x≤7) (ord:raw.Pairwise (·≥·)) (size:μ.card=76):
    Both (enlarged 11 (5/2) (1+5%2) (by decide) (by decide)) μ:=by
  have Z:5%2=1:=by decide
  have M:=congrArg List.sum orig
  simp only [List.sum_cons,YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose,size] at M
  cases raw with
  | nil=>simp at M;omega
  | cons z t=>
    have zcap:=cap z (by simp);have tail:∀v∈t,v≤7:=fun v hv=>cap v (List.mem_cons_of_mem _ hv)
    have inμ:z∈μ.transpose.rowLens:=by rw [←orig];simp
    have zp:=μ.transpose.pos_of_mem_rowLens z inμ
    have tm:12≤t.sum:=by simp only [List.sum_cons] at M;omega
    obtain ⟨ys,F,me,small⟩:=five_seven_load t ord.of_cons tail tm
    have O:skipColumn (z::t) (paritySkip 5)=t:=by simp [skipColumn,paritySkip,Z]
    have del:deleted 5 (z::t)=z:=by simp [deleted,Z]
    let ttail:=remain t ys
    obtain ⟨T,TC⟩:=remain_data F 7 tail
    change ttail.sum+ys.sum=t.sum at T
    have G:39≤ttail.sum:=by simp only [List.sum_cons] at M;omega
    let fund:=32-z
    have charge:fund+5+deleted 5 (z::t)=(staircase 8).card+5%2:=by
      rw [del,staircase_card];change 32-z+5+z=36+1;omega
    apply signed_of_direct_cuts (m:=11) (k:=8) (r:=5) μ (by decide) (by decide) (by decide)
      (by omega:3≤a) (by omega:2≤b) [c] (z::t) [] ys (by simpa using orig) charge
      (by rw [del,Z];omega) (by simpa only [List.nil_append,O] using F) me
      (F.bounded (by intro y hy;obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy;exact min_le_left ..)) (Or.inl Z)
    simp only [List.nil_append,O]
    refine ⟨?_,?_,?_⟩
    · intro T
      have V:5-T.card=Tᶜ.card:=calc
        5-T.card=colors76.length-T.card:=congrArg (·-T.card) color_count.symm
        _=Tᶜ.card:=by simp [Finset.card_compl]
      calc waste t ys T.card ≤ 5*(5-T.card) := small _
           _ ≤ 6*(5-T.card) := Nat.mul_le_mul_right _ (by decide)
           _ = ∑ _i∈Tᶜ,(6:ℕ) := by simp [V,Nat.mul_comm]
           _ ≤ ∑i∈Tᶜ,colors76.get i :=sum_le_sum (fun i _=>color_floor i)
    · change fund+colors76.sum=((a-3)::(b-2)::[c]).sum+ttail.sum
      rw [color_sum];dsimp only [fund];simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at M ⊢;omega
    · intro T
      have u:T.card≤5:=by simpa only [Finset.card_univ,Fintype.card_fin,color_count] using T.card_le_univ
      have L:=clipped_area_bound ttail (by decide:0<7) (by omega:T.card≤7) TC G
      have X:min T.card (a-3)=T.card:=by omega
      have Y:min T.card (b-2)=T.card:=by omega
      have W:min T.card c=T.card:=by omega
      apply (sum_subset_upper colors76 T).trans
      apply (color_price T.card u).trans
      change _≤(((a-3)::(b-2)::c::ttail).map (min T.card)).sum
      simp only [List.map_cons,List.sum_cons,X,Y,W];omega
#print axioms corner76_actual
end
end KiwiLean.S0047.Adaptive
