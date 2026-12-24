import KiwiLean.S0047.EnlargedHighTarget
import KiwiLean.S0047.EnlargedLowTarget
import KiwiLean.S0047.EnlargedProjectedTail

/-! The *actual* partition selected for the short Specht factor by both
integral packing constructions. This is intentionally a sub-packet
theorem, not a finished all-index decomposition of the enlarged square. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset Shape Shape.ArmPacket Greedy
open scoped BigOperators

theorem dense_target_with_specht_of (seeds:ShortArmSeeds) {m r h₁ h₂:ℕ} (μ:YoungDiagram) (hm:101≤m) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (high:(μ.transpose.rowLens.take 8).sum≤2*r+43)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    let k:=m/4;let c:=Demand.palette m k r
    let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
    let top:=(h₁-3)::(h₂-2)::pre
    ∃ B:ℕ,B+5+deleted r l=(staircase k).card+r%2 ∧
      ∃ ys : List ℕ, Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (tailDiagram ys).card=r ∧ SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys) ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        let L:=(top++tail).zip (List.replicate top.length 0++ys)
        ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
          (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
          (∑j,(residual L j-(V j).card))=B :=by
  obtain ⟨B,b,ys,F,E,H,Z,W⟩:=dense_target μ hm R area high pre leading one two
  obtain ⟨sz,occ⟩:=arm_of_load seeds ys E H Z
  exact ⟨B,b,ys,F,E,sz,occ,H,Z,W⟩

theorem low_target_with_specht_of (seeds:ShortArmSeeds) {m r h₁ h₂ h₃ q q₅:ℕ} (μ:YoungDiagram) (hm:22≤m) (hr:0<r) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r) (low:(μ.rowLens.take 4).sum≤2*m+3)
    (l:List ℕ) (rows:μ.rowLens=h₁::h₂::h₃::q::q₅::l) (six:6≤h₁) (fit:h₁≤2*m-2)
    (pos:0<q₅) :
    let a:=Demand.marked m r;let b:=Demand.other m
    ∃ ys:List ℕ,Fits ys (l.map (min 4)) ∧ ys.sum=r ∧ (tailDiagram ys).card=r ∧ SomeSign (armShape (r/2) (1+r%2)) (tailDiagram ys) ∧ (∀i∈ys,i≤4) ∧
      (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      let w:=(h₁-6)::h₂::h₃::q::remain l ys
      ∃U:Option (Fin w.length)→Finset (Fin a.length),∃V:Option (Fin w.length)→Finset (Fin b.length),
        (∀i,(univ.filter (fun j=>i∈U j)).card=a.get i) ∧ (∀i,(univ.filter (fun j=>i∈V j)).card=b.get i) ∧
        U none=∅ ∧ (∀j,(U j).card+(V j).card=j.elim (q₅-r%2) w.get):=by
  obtain ⟨ys,F,E,H,Z,W⟩:=low_target μ hm hr R area low l rows six fit pos
  obtain ⟨sz,occ⟩:=arm_of_load seeds ys E H Z
  exact ⟨ys,F,E,sz,occ,H,Z,W⟩

#print axioms dense_target_with_specht_of
#print axioms low_target_with_specht_of
end
end KiwiLean.S0047.ShortTail
