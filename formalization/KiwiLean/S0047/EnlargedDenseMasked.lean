import KiwiLean.S0047.EnlargedAllIndexPacking
import KiwiLean.S0047.EnlargedGenuineDummyPacket
import KiwiLean.S0047.EnlargedProjectedTail

/-! No independently chosen packet or label: in the dense branch the
actual disjoint-column packing supplies the bottom, short and demanded
single-column labels simultaneously, including the parity deletion. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Finset Greedy Shape Shape.ArmPacket Contraction
open scoped BigOperators

def MaskedPacking (m k r h₁ h₂:ℕ) (μ:YoungDiagram) (pre:List ℕ):Prop :=
  let l:=μ.transpose.rowLens.drop 8
  let tail:=skipColumn l (paritySkip r)
  let top:=(h₁-3)::(h₂-2)::pre
  let σ:=armShape (r/2) (1+r%2)
  let c:=Demand.palette m k r
  ∃ys:List ℕ,Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧
    (tailDiagram ys).card=r ∧ SomeSign σ (tailDiagram ys) ∧
    let L:=(top++tail).zip (List.replicate top.length 0++ys)
    ∃V:Fin L.length→Finset (Fin c.length),
      (∀i:Fin c.length,(univ.filter (fun j:Fin L.length=>i∈V j)).card=c.get i) ∧
      (∀j:Fin L.length,(V j).card≤residual L j) ∧
      let τ:=columnShape (restoreBottom (deleted r l-r%2) (dummyLoads L V))
      τ.card=(staircase k).card ∧ Cut.RegularCyclicShape k τ ∧
      ∃D:ℕ,∀p:Bool,Masked (bottomLetters k D) (hAdd (staircase k) σ) (hAdd τ (tailDiagram ys)) p

theorem all_index_masked_dense_of (seeds:ShortArmSeeds) {m r h₁ h₂:ℕ} (μ:YoungDiagram) (lo:22≤m) (R:r≤Medium.radius m)
    (area:μ.card=(staircase m).card+2*r)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂)
    (notBand:¬r≤bigPairRoom ((h₁-3)::(h₂-2)::pre)) (reg:∀k,8≤k→k≤m-2→Cut.CyclicRegularLevel k) :
    ∃ k:ℕ,8≤k ∧ k≤m-2 ∧ MaskedPacking m k r h₁ h₂ μ pre := by
  let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
  let top:=(h₁-3)::(h₂-2)::pre;let σ:=armShape (r/2) (1+r%2)
  obtain ⟨k,ku,kl,H⟩:=(all_index_dense_or_band μ lo R area pre leading one two).resolve_left notBand
  obtain ⟨B,hB,ys,F,E,young,par,V,demand,capacity,filled,waste⟩:=H
  let L:=(top++tail).zip (List.replicate top.length 0++ys)
  have length:2≤L.length:=by
    simp [L,List.length_zip,top]
    omega
  have z:=genuine_designated_column μ lo area ((two_reserved_gate μ pre leading one two).resolve_left notBand)
  obtain ⟨sz,S⟩:=arm_of_load seeds ys E young par
  have P:=actual_dummy_shape L V length filled waste hB z
  let D:=σ.colLen 0+(staircase k).colLen 0+(hAdd (staircase k) σ).colLen 0
  have room:2*σ.colLen 0≤k+1:=by
    have H:σ.colLen 0≤2:=twoRow_height _ _
    omega
  exact ⟨k,ku,kl,ys,F,E,sz,S,V,demand,capacity,P.1,P.2.1,D,
    signed_bottom_from_packing L V length filled waste hB z (reg k ku kl) σ _ S room
       (by dsimp [D];omega) (by dsimp [D];omega) (by dsimp [D];omega)⟩

#print axioms all_index_masked_dense_of
end
end KiwiLean.S0047.ShortTail
