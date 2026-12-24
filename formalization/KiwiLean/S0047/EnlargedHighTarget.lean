import KiwiLean.S0047.EnlargedHighPacking
import KiwiLean.S0047.EnlargedLiteralTails
import KiwiLean.S0047.EnlargedDemandPalette

/-! No independent choices of shape, tail room, array of demands,
or dummy amount in the dense direct construction. All are determined
from the actual desired partition and the enlarged staircase parameters.
The result is the allocation statement, not an assertion that all these
local packet types have been lifted into the global signed square. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

def paritySkip (r:ℕ) : Option ℕ := if r%2=1 then some 0 else none
def deleted (r:ℕ) (xs:List ℕ) := if r%2=1 then xs.headD 0 else 0

lemma parity_mass (r:ℕ) (xs:List ℕ) :
    (skipColumn xs (paritySkip r)).sum+deleted r xs=xs.sum :=by
  by_cases odd:r%2=1
  · cases xs with
    | nil=>simp [skipColumn,paritySkip,deleted,odd]
    | cons h xs=>simp [skipColumn,paritySkip,deleted,odd,Nat.add_comm]
  · simp [skipColumn,paritySkip,deleted,odd]

theorem dense_target {m r h₁ h₂:ℕ} (μ:YoungDiagram) (hm:101≤m) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    let k:=m/4;let c:=Demand.palette m k r
    let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
    let top:=(h₁-3)::(h₂-2)::pre
    ∃ B:ℕ,B+5+deleted r l=(staircase k).card+r%2 ∧
      ∃ ys : List ℕ, Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        let L:=(top++tail).zip (List.replicate top.length 0++ys)
        ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
          (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
          (∑j,(residual L j-(V j).card))=B :=by
  let k:=m/4;let p:=(2*r+43)/8
  let c:=Demand.palette m k r;let l:=μ.transpose.rowLens.drop 8
  let xs:=skipColumn l (paritySkip r);let top:=(h₁-3)::(h₂-2)::pre
  have P:8*p≤2*r+43:=by dsimp [p];omega
  obtain ⟨kh,km,Klo,_,_⟩:=admissible_large_index (p:=p) hm R rfl P
  change 8≤k at kh
  change k≤m-2 at km
  change p+4≤(staircase k).card-2*k at Klo
  obtain ⟨len,sz,values⟩:=Demand.real_palette (r:=r) (by omega:22≤m) kh km R
  change c.length+(m-k-2)%2=2*m-2*k at len
  change c.sum+triangle k+r%2=triangle m+r at sz
  have Ck:triangle k=(staircase k).card:=by rw [staircase_card];rfl
  have Cm:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  rw [Ck,Cm] at sz
  have Dm:=Demand.palette_as_fin m k r
  change (∑i:Fin c.length,c.get i)=c.sum at Dm
  have bound (i:Fin c.length):(k+1)/2≤c.get i ∧ c.get i≤m-2:=values _ (List.get_mem ..)
  obtain ⟨ord,cap,A⟩:=dense_geometry μ area high (paritySkip r)
  have room:=dense_available μ (by omega) R area high (paritySkip r)
  have capAll:= (dense_geometry μ area high none).2.1
  change ∀x∈l,x≤p at capAll
  have rm:deleted r l≤p:=by
    by_cases E:r%2=1
    · simp only [deleted,ite_eq_left E];cases L:l with
      | nil=>simp
      | cons a l'=>exact capAll a (by simp [L])
    · simp [deleted,E]
  have no:r%2=0→deleted r l=0:=by intro H;simp [deleted,H]
  have cost:=parity_mass r l
  change xs.sum+deleted r l=l.sum at cost
  have full: (μ.transpose.rowLens.take 8).sum+l.sum=μ.card:=by
    dsimp [l]
    rw [←List.sum_append,List.take_append_drop,μ.transpose.sum_rowLens_eq_card,YoungDiagram.card_transpose]
  rw [leading,List.sum_cons,List.sum_cons] at full
  have topS:top.sum+5=h₁+h₂+pre.sum:=by change (h₁-3+(h₂-2+pre.sum))+5=h₁+h₂+pre.sum;omega
  have topBound:top.sum≤2*r+43:=by rw [leading,List.sum_cons,List.sum_cons] at high;omega
  let B:=(staircase k).card+r%2-(5+deleted r l)
  have exactB:B+5+deleted r l=(staircase k).card+r%2:=by dsimp [B];omega
  have reserve:(staircase k).card≤B+4+p:=by
    by_cases e:r%2=0
    · have :=no e;omega
    · omega
  have total:B+(∑i:Fin c.length,c.get i)+r=top.sum+xs.sum:=by omega
  have mass:(staircase m).card≤(∑i:Fin c.length,c.get i)+(staircase (m/4)).card+1:=by
    change (staircase m).card≤_+(staircase k).card+1;omega
  have pack:=high_packing (m:=m) (r:=r) (p:=p) (q:=p) (B:=B) hm R P le_rfl top xs ord cap room A topBound c.get
    (fun i=>by have :=(bound i).1;omega) (fun i=>(bound i).2) (by omega) reserve mass total
  exact ⟨B,exactB,pack⟩

#print axioms dense_target
end
end KiwiLean.S0047.ShortTail.Greedy
