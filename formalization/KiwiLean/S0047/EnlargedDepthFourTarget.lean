import KiwiLean.S0047.EnlargedDepthFourAllocation
import KiwiLean.S0047.EnlargedTwistedIntermediateTarget

namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

theorem depth_four_target {m r h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram)
    (hm:m=10∨m=12) (C:depthFourCheck m r=true)
    (area:μ.card=(staircase m).card+2*r) (W3:h₁+h₂+h₃≤2*m-2)
    (W4:2*m+4≤h₁+h₂+h₃+q)
    (l:List ℕ) (rows:μ.rowLens=h₁::h₂::h₃::q::q₅::l) (six:6≤h₁) (pos:0<q₅) :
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
  have D:q₅≤q:=(List.pairwise_cons.mp sorted.of_cons.of_cons.of_cons).1 _ (by simp)
  have Q:q≤h₃:=(List.pairwise_cons.mp sorted.of_cons.of_cons).1 _ (by simp)
  have tailOrd:∀v∈l,v≤q₅:=fun v hv=> (List.pairwise_cons.mp sorted.of_cons.of_cons.of_cons.of_cons).1 v hv
  have shape:=depth_four_rows_mem hm B A Q W3 W4
  have budget:=(depth_four_check_extract C shape pos D).1
  have full:=μ.sum_rowLens_eq_card
  rw [rows] at full
  change h₁+(h₂+(h₃+(q+(q₅+l.sum))))=μ.card at full
  have T:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  have enough:h₁+h₂+h₃+q+q₅≤triangle m:=by
    rcases hm with rfl|rfl <;> norm_num [triangle] at W3 ⊢ <;> omega
  have hs:l.sum=triangle m+r-h₁-h₂-h₃-q-q₅+r:=by omega
  have cap:∀i∈l,i≤max 4 q₅:=fun i hi=>le_trans (tailOrd i hi) (le_max_right _ _)
  have clip:=clip_budget l (le_max_left 4 q₅) cap
  rw [←hs] at budget
  have room:r+4≤(l.map (min 4)).sum:=Nat.le_of_mul_le_mul_left (le_trans budget clip) (by omega)
  obtain ⟨ys,F,E,H,Z⟩:=admissible_load (l.map (min 4)) r
    (sorted.of_cons.of_cons.of_cons.of_cons.of_cons.map (min 4) (fun _ _ h=>by omega))
    (by intro i hi;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi;exact min_le_left _ _) (by split <;>omega)
  obtain ⟨mass,bd⟩:=remain_data F q₅ tailOrd
  have hm10:10≤m:=by omega
  obtain ⟨la,len,sz,al,bl⟩:=Demand.intermediate_low_palette (m:=m) (r:=r) hm10
  change a.sum+b.sum+6+r%2=triangle m+r at sz
  have Sa:=Demand.sum_get a;have Sb:=Demand.sum_get b
  have mass':(remain l ys).sum=triangle m+r-h₁-h₂-h₃-q-q₅:=by omega
  have total:(∑i:Fin a.length,a.get i)+(∑i:Fin b.length,b.get i)=
      (h₁-6)+h₂+h₃+q+(q₅-r%2)+(remain l ys).sum:=by omega
  obtain pack:=depth_four_allocation (remain l ys) C shape pos D bd mass' total
  exact ⟨ys,F,E,H,Z,pack⟩

#print axioms depth_four_target
end
end KiwiLean.S0047.ShortTail
