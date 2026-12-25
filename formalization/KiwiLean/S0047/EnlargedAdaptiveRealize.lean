import KiwiLean.S0047.EnlargedAdaptiveFinalMap
import KiwiLean.S0047.EnlargedAdaptiveLoans
import KiwiLean.S0047.EnlargedAdaptiveNumericRead
/-! Close the small adaptive-prefix alternative on the literal column
list of the target as soon as its finite arithmetic checks pass. Both
ordinary and dummy cuts use one and the same occupied-column witness. -/
namespace KiwiLean.S0047.Adaptive
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Shape ShortTail ShortTail.Greedy ColumnLR Finset
open scoped BigOperators

private lemma le_append {x y u v:List ℕ} (a:List.Forall₂ (·≤·) x y) (b:List.Forall₂ (·≤·) u v):
    List.Forall₂ (·≤·) (x++u) (y++v):=by
  induction a with
  | nil=>exact b
  | cons h _ ih=>exact .cons h ih

lemma head_budget_data (mid:List ℕ) {a q u h₁ h₂:ℕ} (aU:a≤8) (nz:a=0 ∨ 4≤q)
    (qu:q≤u) (h1:3≤h₁) (h2:2≤h₂):
    let H:=((h₁-3)::(h₂-2)::mid)++loanHead a u q
    let V:=(h₁::h₂::mid)++loanCols a u q
    H.sum+5+a=V.sum ∧ List.Forall₂ (·≤·) H V:=by
  have E:List.Forall₂ (·≤·) mid mid:=by induction mid with
                                          | nil=>exact .nil
                                          | cons _ l ih=>exact .cons le_rfl ih
  have EL:List.Forall₂ (·≤·) (loanHead a u q) (loanCols a u q):=by
    by_cases z:a=0
    · simp [loanCols,loanHead,z]
    · simp only [loanCols,loanHead,ite_eq_right z]
      exact .cons (Nat.sub_le ..) (.cons (Nat.sub_le ..) .nil)
  refine ⟨?_,le_append (List.Forall₂.cons (Nat.sub_le ..) (List.Forall₂.cons (Nat.sub_le ..) E)) EL⟩
  by_cases z:a=0
  · simp [loanCols,loanHead,z];omega
  · have Q:4≤q:=nz.resolve_left z
    simp only [loanCols,loanHead,ite_eq_right z,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega

theorem adaptive_actual_cuts {m r d q u h₁ h₂:ℕ} (μ:YoungDiagram)
    (hm:10≤m) (good:numericQ m r d q=true)
    (J:2≤chosenDepth m d) (qp:0<q) (qu:q≤u) (h1:3≤h₁) (h2:2≤h₂)
    (mid raw:List ℕ)
    (whole:h₁::h₂::(mid++loanCols (borrow m r d q) u q++raw)=μ.transpose.rowLens)
    (count:mid.length=chosenDepth m d-2-(if borrow m r d q=0 then 0 else 2))
    (trueLen:((h₁::h₂::mid)++loanCols (borrow m r d q) u q).length=chosenDepth m d)
    (minHead:∀x∈(h₁::h₂::mid)++loanCols (borrow m r d q) u q,q≤x)
    (maxHead:((h₁::h₂::mid)++loanCols (borrow m r d q) u q).sum≤boundCols m r d)
    (uBound:u+(chosenDepth m d-1)*q≤boundCols m r d)
    (rawcap:∀v∈raw,v≤q) (ro:raw.Pairwise (·≥·))
    (target:μ.card=degree m r) (more:boundCols m r d<degree m r):
    Both (enlarged m (r/2) (1+r%2) (by omega) (by omega)) μ:=by
  let k:=pivot m r d q;let a:=borrow m r d q;let j:=chosenDepth m d;let S:=boundCols m r d
  let pre:=(h₁::h₂::mid)++loanCols a u q
  let xs:=skipColumn raw (paritySkip r);let z:=deleted r raw
  let c:=Demand.palette m k r;let top:=(h₁-3)::(h₂-2)::mid
  let head:=top++loanHead a u q
  have preFull:pre++raw=μ.transpose.rowLens:=by simpa only [pre,a,List.cons_append,List.append_assoc] using whole
  have total:pre.sum+raw.sum=degree m r:=by rw [←List.sum_append,preFull,YoungDiagram.sum_rowLens_eq_card,YoungDiagram.card_transpose,target]
  have preBound:pre.sum≤S:=maxHead
  have preLen:pre.length=j:=trueLen
  obtain ⟨K,U,step,paid,loan⟩:=scalar_data good
  change 8≤k at K;change k≤m-2 at U
  change 2*k+max (q+4) (S+5-2*m-(j-2)*q)≤triangle k at step
  change (r-a+4)*max 4 q≤4*(degree m r-S-r%2*q) at paid
  change a=0 ∨ 4≤q ∧ 4≤j at loan
  have sw:a=0∨4≤q:=loan.imp_right And.left
  obtain ⟨ar,ae,evenA⟩:=@loan_range m r d q
  change a≤r at ar;change a≤8 at ae
  obtain ⟨symR,csize,cpos⟩:=@ColumnLR.actual_palette m k r hm K U
  change c.length+(m-k-2)%2=2*m-2*k at symR
  change c.sum+triangle k+r%2=triangle m+r at csize
  have pcols:=head_budget_data mid ae sw qu h1 h2
  change head.sum+5+a=pre.sum ∧ List.Forall₂ (·≤·) head pre at pcols
  obtain ⟨cz,rz,xc⟩:=Medium.deleted_cost r raw rawcap
  have mass:=parity_mass r raw
  change xs.sum + z=raw.sum at mass
  change z≤q at cz;change z≤r%2*q at rz
  have xsOrd:xs.Pairwise (·≥·):=by
    by_cases odd:r%2=1
    · cases e:raw with
      | nil=>simp [xs,e,skipColumn,paritySkip,odd]
      | cons w t=>simpa [xs,e,skipColumn,paritySkip,odd] using (List.pairwise_cons.mp (e ▸ ro)).2
    · simpa [xs,skipColumn,paritySkip,odd] using ro
  have zp:r%2≤z:=by
    by_cases odd:r%2=1
    · cases e:raw with
      | nil=>rw [e,List.sum_nil] at total;omega
      | cons x t=>
        have inμ:x∈μ.transpose.rowLens:=by rw [←preFull,e];simp
        have px:=μ.transpose.pos_of_mem_rowLens _ inμ
        simp only [z,e,deleted,odd,ite_true,List.headD_cons];omega
    · omega
  let B:=triangle k+r%2-(5+z)
  have payB:B+5+z=triangle k+r%2:=by
    have :=le_max_left (q+4) (S+5-2*m-(j-2)*q);dsimp only [B];omega
  have geom:S-(j-1)*q≤B+c.length:=short_head_budget (by omega) qp rz (by omega) payB step symR U
  have rm:degree m r-S-r%2*q≤xs.sum:=by omega
  obtain ⟨ys,F,me,small,par,waste0⟩:=short_tail_of_area ar evenA xs xsOrd xc rm paid
  change ys.sum=r-a at me
  let YY:=loanLoads a++ys;let XX:=loanCols a u q++xs;let ttail:=remain xs ys
  have ext:=loan_data (m:=m) (r:=r) (d:=d) a rfl qu sw uBound xs ys F me par waste0
  change Fits YY (XX.map (min 4)) ∧ YY.sum=r ∧
    (r%2=1 ∨ ∀ i : ℕ, 0 < i → YY.count i%2=0) ∧ remain XX YY=loanHead a u q++ttail ∧
    ∀t,waste XX YY t≤upperWaste m r d q t at ext
  obtain ⟨exF,exM,exP,exR,exW⟩:=ext
  obtain ⟨rawM,rawC⟩:=remain_data F q xc
  change ttail.sum+ys.sum=xs.sum at rawM
  have Ck:triangle k=(staircase k).card:=by rw [staircase_card];rfl
  have nm:degree m r=triangle m+2*r:=rfl
  have tally:B+c.sum=head.sum+ttail.sum:=by omega
  have sz:B+c.sum=top.sum+(remain XX YY).sum:=by
    rw [exR,List.sum_append];simpa only [head,List.sum_append,Nat.add_assoc] using tally
  apply signed_of_direct_cuts μ hm K U h1 h2 mid raw (loanCols a u q) YY whole
    (payB.trans (congrArg (·+r%2) Ck)) zp exF exM (exF.bounded (by
       intro y hy;obtain ⟨v,_,rfl⟩:=List.mem_map.mp hy;exact min_le_left ..)) exP
  refine ⟨fun T=>(exW _).trans (actual_subset_cuts good T).1,sz,?_⟩
  intro T
  have td:T.card≤c.length:=by simpa using T.card_le_univ
  change (∑i∈T,c.get i)≤((top++remain XX YY).map (min T.card)).sum
  rw [exR,←List.append_assoc];change (∑i∈T,c.get i)≤((head++ttail).map (min T.card)).sum
  by_cases none:T=∅
  · simp [none]
  have pos:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr none)
  by_cases low:T.card≤q
  · have hq:q≤h₁:=minHead _ (by simp)
    have hq':q≤h₂:=minHead _ (by simp)
    have mids:∀x∈mid,q≤x:=fun x hx=>minHead _ (by simp [hx])
    have massTail:triangle m+r+a-S-r%2*q≤ttail.sum:=by omega
    have lo:=low_ordinary_columns mid ttail qp low hq hq' qu le_rfl mids rawC count massTail
    exact ((actual_subset_cuts good T).2 pos low).trans (by simpa only [head,top,List.cons_append,List.append_assoc] using lo)
  · have omitted:c.length-T.card≤∑i∈Tᶜ,c.get i:=calc
      _=∑_i∈Tᶜ,(1:ℕ):=by simp [c,Finset.card_compl]
      _≤_:=sum_le_sum (fun i _=>cpos _ (List.get_mem ..))
    have R:=T.sum_add_sum_compl c.get;have C:(∑i:Fin c.length,c.get i)=c.sum:=Demand.palette_as_fin ..
    apply high_ordinary_columns head pre ttail (fun v hv=>(rawC v hv).trans (by omega))
      preLen minHead preBound pcols.2 (by omega) td geom omitted
    rw [Nat.add_assoc,R,C];exact tally
#print axioms adaptive_actual_cuts
end
end KiwiLean.S0047.Adaptive
