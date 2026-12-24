import KiwiLean.S0047.EnlargedMediumPack
import KiwiLean.S0047.EnlargedMediumEighth

/-! No independently assigned demands, cap, discarded column, or Hall
assumptions for the 4,910 nonzero medium-index parameters. Uses the
same actual shape definition as the large-index branch. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Finset Greedy
open scoped BigOperators

theorem medium_target {m r h₁ h₂:ℕ} (μ:YoungDiagram) (lo:22≤m) (hi:m≤100) (R:r≤radius m)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    let k:=bottom m;let c:=Demand.palette m k r
    let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
    let top:=(h₁-3)::(h₂-2)::pre
    ∃ B:ℕ,B+5+deleted r l=(staircase k).card+r%2 ∧
      ∃ ys : List ℕ, Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        let L:=(top++tail).zip (List.replicate top.length 0++ys)
        ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
          (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
          (∑j,(residual L j-(V j).card))=B :=by
  let k:=bottom m;let p:=heightBound r;let c:=Demand.palette m k r
  let l:=μ.transpose.rowLens.drop 8;let xs:=skipColumn l (paritySkip r)
  let top:=(h₁-3)::(h₂-2)::pre
  have K:=every_parameter lo hi R
  have geom:8≤k ∧ k≤m-2 ∧ p+4≤triangle k-2*k ∧ 2*r+43+p+5≤triangle k-2*k+2*m ∧ 4≤p:=by
    simp only [good,Bool.and_eq_true,decide_eq_true_eq] at K
    dsimp [k,p];tauto
  have R3:2*r≤3*m+4:=by unfold radius at R;split at R <;>omega
  obtain ⟨len,sz,_⟩:=Demand.real_palette (r:=r) lo geom.1 geom.2.1 R3
  change c.length+(m-k-2)%2=2*m-2*k at len
  change c.sum+triangle k+r%2=triangle m+r at sz
  have Ck:triangle k=(staircase k).card:=by rw [staircase_card];rfl
  have Cm:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  have minLen:=dense_eight μ lo area high
  have PL:pre.length=6:=by
    have M:=List.length_take_of_le minLen;rw [leading] at M;change pre.length+1+1=8 at M;omega
  obtain ⟨q,H,T,qBound⟩:=eight_point μ.transpose.rowLens μ.transpose.rowLens_sorted.pairwise minLen
  have qp:q≤heightBound r:=by unfold heightBound;omega
  rw [leading] at H
  have X₁:=H h₁ (by simp);have X₂:=H h₂ (by simp)
  have PP:∀z∈pre,q≤z:=fun z h=>H _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  obtain ⟨del,do',cap⟩:=deleted_cost r l T
  have ord:= (dense_geometry μ area high (paritySkip r)).1
  have room:=dense_available μ lo R3 area high (paritySkip r)
  have price:=parity_mass r l
  change xs.sum + deleted r l = l.sum at price
  have full: (μ.transpose.rowLens.take 8).sum+l.sum=μ.card:=by
    dsimp [l]
    rw [←List.sum_append,List.take_append_drop,μ.transpose.sum_rowLens_eq_card,YoungDiagram.card_transpose]
  rw [leading,List.sum_cons,List.sum_cons] at full high
  have topS:top.sum+5=h₁+h₂+pre.sum:=by change (h₁-3+(h₂-2+pre.sum))+5=h₁+h₂+pre.sum;omega
  let B:=triangle k+r%2-(5+deleted r l)
  have exactB:B+5+deleted r l=triangle k+r%2:=by dsimp [B];change q≤p at qp;omega
  have twice:=geom.2.2.2.1
  have headPay:top.sum≤B+c.length:=by
    have D:deleted r l≤p:=del.trans qp
    omega
  have total:B+c.sum+r=top.sum+xs.sum:=by omega
  have bound:boundMass m r+r≤xs.sum+r%2*q:=by
    unfold boundMass
    have big: r+43≤triangle m:=by
      have mul:=Nat.mul_le_mul_left m lo
      have szT:=staircase_card_double m
      nlinarith only [lo,R3,Cm,szT,mul]
    omega
  have pack:=medium_pack (B:=B) lo hi R pre xs PL X₁ X₂ PP qp ord cap room headPay bound total
  exact ⟨B,exactB.trans (by rw [Ck]),pack⟩

#print axioms medium_target
end
end KiwiLean.S0047.ShortTail.Medium
