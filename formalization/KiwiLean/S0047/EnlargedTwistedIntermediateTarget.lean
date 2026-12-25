import KiwiLean.S0047.EnlargedTwistedIntermediateAllocation
import KiwiLean.S0047.EnlargedTwistedIntermediateTail
import KiwiLean.S0047.EnlargedLowTarget
namespace KiwiLean.S0047.ShortTail.Demand
open OAI.Saxl Finset
open scoped BigOperators
theorem intermediate_low_palette {m r:ℕ} (hm:10≤m)  :
    (marked m r).length=4 ∧
    (marked m r).length+(other m).length+(m-6)%2=2*m-7 ∧
    (marked m r).sum + (other m).sum +6+r%2=triangle m+r ∧
    (∀v∈marked m r,2≤v) ∧ (∀v∈other m,2≤v) :=by
  let l:=m-6
  have E:3+l+3=m:=by dsimp [l];omega
  have M:=middle_mass 3 l;have L:=middle_len 3 l
  have tri:triangle m=triangle (3+l)+(3+l+1)+(3+l+2)+(3+l+3):=by
    rw [←E,show 3+l+3=3+l+1+1+1 by omega,triangle_succ,triangle_succ,triangle_succ]
  have N:triangle 3=6:=by decide
  refine ⟨rfl,?_,?_,?_,?_⟩
  · change 4+((middle 3 l).length+1)+l%2=2*m-7;omega
  · rw [marked,four_sum];change _+((m-2)+(middle 3 l).sum)+6+r%2=triangle m+r;omega
  · intro v hv;obtain ⟨lo,hi⟩:=four_bounds hv;omega
  · intro v hv;rw [other,List.mem_cons] at hv;rcases hv with rfl|sub
    · omega
    · obtain ⟨lo,hi⟩:=middle_bounds 3 l v sub;omega


end KiwiLean.S0047.ShortTail.Demand

namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators
theorem intermediate_low_target {m r h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram) (hm:ColumnLR.IntermediateIndex m) (hr:0<r) (odd:m%2=1→2*r<m+1) (even:m%2=0→2*r<3*m+6)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (l:List ℕ) (rows:μ.rowLens=h₁::h₂::h₃::q::q₅::l) (six:6≤h₁) (fit:h₁≤2*m-2)
    (pos:0<q₅) :
    let a:=Demand.marked m r;let b:=Demand.other m
    ∃ ys:List ℕ,Fits ys (l.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
      (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      let w:=(h₁-6)::h₂::h₃::q::remain l ys
      ∃U:Option (Fin w.length)→Finset (Fin a.length),∃V:Option (Fin w.length)→Finset (Fin b.length),
        (∀i,(univ.filter (fun j=>i∈U j)).card=a.get i) ∧ (∀i,(univ.filter (fun j=>i∈V j)).card=b.get i) ∧
        U none=∅ ∧ (∀j,(U j).card+(V j).card=j.elim (q₅-r%2) w.get):=by
  let a:=Demand.marked m r;let b:=Demand.other m
  have sorted:=μ.rowLens_sorted.pairwise
  rw [rows] at sorted
  have A:h₂≤h₁:=(List.pairwise_cons.mp sorted).1 _ (by simp)
  have B:h₃≤h₂:=(List.pairwise_cons.mp sorted.of_cons).1 _ (by simp)
  have C:q≤h₃:=(List.pairwise_cons.mp sorted.of_cons.of_cons).1 _ (by simp)
  have D:q₅≤q:=(List.pairwise_cons.mp sorted.of_cons.of_cons.of_cons).1 _ (by simp)
  have tailOrd:∀v∈l,v≤q:=fun v hv=> (List.pairwise_cons.mp sorted.of_cons.of_cons.of_cons).1 v (List.mem_cons_of_mem _ hv)
  obtain ⟨ys,F,E,H,Z⟩:=literal_intermediate_short μ hm odd even area low (some 0) none
  change Fits ys (List.map (min 4) (skipColumn (skipColumn (μ.rowLens.drop 4) (some 0)) none)) at F
  rw [rows] at F
  change Fits ys (l.map (min 4)) at F
  obtain ⟨mass,cap⟩:=remain_data F q tailOrd
  have h4:h₁+(h₂+(h₃+(q+0)))≤2*m+3:=by simpa [rows] using low
  have full:=μ.sum_rowLens_eq_card
  rw [rows] at full
  change h₁+(h₂+(h₃+(q+(q₅+l.sum))))=μ.card at full
  have hm13:13≤m:=by unfold ColumnLR.IntermediateIndex at hm;omega
  obtain ⟨la,len,sz,al,bl⟩:=Demand.intermediate_low_palette (by omega:10≤m)
  change a.length=4 at la
  change a.length+b.length+(m-6)%2=2*m-7 at len
  change a.sum+b.sum+6+r%2=triangle m+r at sz
  have T:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  rw [T] at sz
  have Sa:=Demand.sum_get a;have Sb:=Demand.sum_get b
  have ga (i:Fin a.length):2≤a.get i:=al _ (List.get_mem ..)
  have gb (i:Fin b.length):2≤b.get i:=bl _ (List.get_mem ..)
  have qmax:q≤(2*m+3)/4:=by omega
  have lowArea:triangle m+r-2*m-3-r%2≤((q₅-r%2)::remain l ys).sum:=by
    simp only [List.sum_cons];omega
  have slots:2*m≤a.length+b.length+8:=by omega
  have sat:q+7≤a.length+b.length:=by omega
  have total:(∑i:Fin a.length,a.get i)+(∑i:Fin b.length,b.get i)=
      (h₁-6)+h₂+h₃+q+(q₅-r%2)+(remain l ys).sum:=by omega
  have xD:h₁-6≤a.length+b.length:=by omega
  have yD:h₂≤a.length+b.length:=by omega
  have zD:h₃≤a.length+b.length:=by omega
  obtain pack:=intermediate_low_allocation (m:=m) (r:=r) (q:=q) (x:=h₁-6) (y:=h₂) (z:=h₃) (u:=q) (c:=q₅-r%2)
    (remain l ys) hm odd even hr qmax (by omega) (by omega) (by omega) rfl (by omega)
    cap (by omega) lowArea ga gb total slots sat xD yD zD
  exact ⟨ys,F,E,H,Z,pack⟩


#print axioms intermediate_low_target
end
end KiwiLean.S0047.ShortTail
