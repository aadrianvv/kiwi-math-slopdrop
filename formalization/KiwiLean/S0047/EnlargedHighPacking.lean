import KiwiLean.S0047.EnlargedReservedLiteral
import KiwiLean.S0047.EnlargedRealCutAll

/-! The two families of Hall bounds meet on the *same* finite capacities.
For index at least 101 the true integral packing is produced, not an
inequality for every subset conditional on the existence of a packing.
The prefix may include separately reserved top/odd cells. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

def rests (xs : List (ℕ×ℕ)) := xs.map (fun v=>v.1-v.2)

private lemma rests_blank (l xs ys:List ℕ) :
    rests ((l++xs).zip (List.replicate l.length 0++ys))=l++rests (xs.zip ys):=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp only [List.length_cons,List.replicate_succ,List.cons_append,List.zip_cons_cons,rests,List.map_cons,Nat.sub_zero] at ih ⊢;rw [ih]

private lemma fit_rests : ∀ (xs ys:List ℕ), Fits ys (xs.map (min 4)) →
    (rests (xs.zip ys)).sum+ys.sum=xs.sum
  | [],_,h=>by cases h;rfl
  | a::xs,_,h=>by
    cases h with
    | @cons v _ vs _ hv f =>
      have IH:=fit_rests xs vs f
      have va:v≤a:=hv.trans (min_le_right _ _)
      change (a-v+(rests (xs.zip vs)).sum)+(v+vs.sum)=a+xs.sum
      omega

private lemma rests_bound (xs ys:List ℕ) (q:ℕ) (bound:∀x∈xs,x≤q) :
    ∀z∈rests (xs.zip ys),z≤q:=by
  intro z hz
  obtain ⟨⟨x,y⟩,h,rfl⟩:=List.mem_map.mp hz
  have B:=bound x (List.of_mem_zip h).1
  change x-y≤q;omega

private lemma sum_residual (L:List (ℕ×ℕ)) (f:ℕ→ℕ) :
    (∑j:Fin L.length,f (residual L j))=((rests L).map f).sum:=by
  rw [←List.sum_ofFn,rests,List.map_map]
  apply congrArg List.sum
  exact List.ofFn_getElem_eq_map L (fun v=>f (v.1-v.2))

theorem high_packing {D m r p q B:ℕ} (hm:101≤m) (R:2*r≤3*m+4) (pp:8*p≤2*r+43) (qp:q≤p)
    (head xs:List ℕ) (ord:xs.Pairwise (·≥·)) (cap:∀i∈xs,i≤q) (room:r+4≤(xs.map (min 4)).sum)
    (area:(staircase m).card≤xs.sum+43+q) (headCap:head.sum≤2*r+43)
    (a:Fin D→ℕ) (lo:∀i,1≤a i) (hi:∀i,a i≤m-2)
    (Dlb:2*m-2*(m/4)-1≤D) (reserve:(staircase (m/4)).card≤B+4+p)
    (mass:(staircase m).card≤(∑i,a i)+(staircase (m/4)).card+1)
    (total:B+(∑i,a i)+r=head.sum+xs.sum) :
    ∃ ys : List ℕ, Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧
      (∀i∈ys,i≤4) ∧ (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      let L:=(head++xs).zip (List.replicate head.length 0++ys)
      ∃ V:Fin L.length→Finset (Fin D),(∀i,(univ.filter (fun j=>i∈V j)).card=a i) ∧
        (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
        (∑j,(residual L j-(V j).card))=B:=by
  obtain ⟨ys,F,E,H,Z,W⟩:=actual_dummy_all hm R (by omega:8*p≤3*m+47) qp xs ord cap room a hi mass
  have s:=fit_rests xs ys F
  have A:(staircase m).card≤(rests (xs.zip ys)).sum+r+43+q:=by omega
  have tot:B+(∑i,a i)=head.sum+(rests (xs.zip ys)).sum:=by omega
  let L:=(head++xs).zip (List.replicate head.length 0++ys)
  have cut:=real_cut_all hm R pp qp head (rests (xs.zip ys)) headCap (rests_bound xs ys q cap) A a lo hi Dlb reserve tot
  refine ⟨ys,F,E,H,Z,reserve_true a head xs ys W ?_ ?_⟩
  · have S:=sum_residual L id
    rw [show rests L=head++rests (xs.zip ys) from rests_blank ..] at S
    simpa [List.sum_append] using tot.trans (by simpa using S.symm : head.sum+(rests (xs.zip ys)).sum=∑j,residual L j)
  · change ∀T:Finset (Fin D),(∑i∈T,a i)≤∑j,min (residual L j) T.card
    intro T
    have S:=sum_residual L (min T.card)
    rw [show rests L=head++rests (xs.zip ys) from rests_blank ..] at S
    have J: (∑j,min (residual L j) T.card)=∑j,min T.card (residual L j):= by
      apply sum_congr rfl;intro j _;exact min_comm .. 
    exact (cut T).trans_eq (S.symm.trans J.symm)

#print axioms high_packing
end
end KiwiLean.S0047.ShortTail.Greedy
