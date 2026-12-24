import KiwiLean.S0047.EnlargedLowAllocation
import KiwiLean.S0047.EnlargedLiteralTails
import KiwiLean.S0047.EnlargedLowPalette

/-! Full low-branch allocation on the literal rows of the desired output
partition; no assumed Hall inequalities, upper bounds on a mystery
list of demands, or independent choice of the parity and short cells. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

def remain : List ℕ→List ℕ→List ℕ
 | x::xs,y::ys => (x-y)::remain xs ys
 | _,_ => []

lemma remain_data : ∀{xs ys:List ℕ} (_F:Fits ys (xs.map (min 4))) (q:ℕ), (∀x∈xs,x≤q)→
    (remain xs ys).sum+ys.sum=xs.sum ∧ ∀x∈remain xs ys,x≤q
 | [],_,F,q,_=>by cases F;simp [remain]
 | a::xs,_,F,q,H=>by
   cases F with
   | @cons v _ vs _ hv f =>
     obtain ⟨s,t⟩:=remain_data f q (fun x z=>H x (List.mem_cons_of_mem _ z))
     have va:v≤a:=hv.trans (min_le_right _ _)
     have aq:=H a (by simp)
     change (a-v+(remain xs vs).sum)+(v+vs.sum)=a+xs.sum ∧ _
     refine ⟨by omega,?_⟩;intro x z
     change x∈(a-v)::remain xs vs at z
     rcases List.mem_cons.mp z with rfl|w
     · omega
     · exact t x w

theorem low_target {m r h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram) (hm:22≤m) (hr:0<r) (R:2*r≤3*m+4)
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
  obtain ⟨ys,F,E,H,Z⟩:=literal_low_short μ hm R area low (some 0) none
  change Fits ys (List.map (min 4) (skipColumn (skipColumn (μ.rowLens.drop 4) (some 0)) none)) at F
  rw [rows] at F
  change Fits ys (l.map (min 4)) at F
  obtain ⟨mass,cap⟩:=remain_data F q tailOrd
  have h4:h₁+(h₂+(h₃+(q+0)))≤2*m+3:=by simpa [rows] using low
  have full:=μ.sum_rowLens_eq_card
  rw [rows] at full
  change h₁+(h₂+(h₃+(q+(q₅+l.sum))))=μ.card at full
  obtain ⟨la,len,sz,al,bl⟩:=Demand.low_palette hm R
  change a.length=4 at la
  change a.length+b.length+(m-6)%2=2*m-7 at len
  change a.sum+b.sum+6+r%2=triangle m+r at sz
  have T:triangle m=(staircase m).card:=by rw [staircase_card];rfl
  rw [T] at sz
  have Sa:=Demand.sum_get a;have Sb:=Demand.sum_get b
  have ga (i:Fin a.length):2≤a.get i ∧ a.get i≤m-2:=al _ (List.get_mem ..)
  have gb (i:Fin b.length):2≤b.get i ∧ b.get i≤m-2:=bl _ (List.get_mem ..)
  obtain pack:=low_allocation (m:=m) (r:=r) (q:=q) (x:=h₁-6) (y:=h₂) (z:=h₃) (u:=q) (c:=q₅-r%2)
    (remain l ys) a.get b.get hm hr (by omega) (by omega) la.le (by omega) (by omega) (by omega) rfl (by omega)
    cap (by omega) (by omega) (by omega) (by omega)
    (by change (staircase m).card+r≤(q₅-r%2+(remain l ys).sum)+2*m+4;omega)
    (fun i=>(ga i).1) (fun i=>(ga i).2) (fun i=>(gb i).1) (fun i=>(gb i).2) (by omega)
  exact ⟨ys,F,E,H,Z,pack⟩

#print axioms low_target
end
end KiwiLean.S0047.ShortTail
