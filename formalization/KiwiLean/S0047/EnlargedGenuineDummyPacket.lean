import KiwiLean.S0047.EnlargedStaircaseResidue
import KiwiLean.S0047.EnlargedProjectedShape
import KiwiLean.S0047.EnlargedHighTarget

/-! The integer packing fixes the bottom Specht label; the two reserved
columns put that very label in the signed cyclic staircase theorem. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Finset Shape Contraction
open scoped BigOperators

lemma genuine_designated_column {m r:ℕ} (μ:YoungDiagram) (hm:22≤m)
    (area:μ.card=(staircase m).card+2*r)
    (high:(μ.transpose.rowLens.take 8).sum≤2*r+43) :
    r%2≤deleted r (μ.transpose.rowLens.drop 8):=by
  by_cases odd:r%2=1
  · rcases E:μ.transpose.rowLens.drop 8 with _|⟨a,t⟩
    · have X:(μ.transpose.rowLens.take 8).sum=μ.card:=by
        have S:=congrArg List.sum (μ.transpose.rowLens.take_append_drop 8)
        simpa [E,μ.transpose.sum_rowLens_eq_card,YoungDiagram.card_transpose] using S
      have g:=staircase_card_double m
      nlinarith only [X,high,area,g,hm,Nat.mul_le_mul_right m hm]
    · have mem:a∈μ.transpose.rowLens:=List.mem_of_mem_drop (l:=μ.transpose.rowLens) (i:=8) (by rw [E];simp)
      have pos:=μ.transpose.pos_of_mem_rowLens a mem
      simp only [odd,deleted,ite_true,List.headD_cons];omega
  · have Z:r%2=0:=by omega
    simp [deleted,Z]

theorem signed_bottom_from_packing {k D d B z o:ℕ} (L:List (ℕ×ℕ))
    (V:Fin L.length→Finset (Fin d)) (two:2≤L.length)
    (sat:∀i∈occupied L,(V i).card=residual L i)
    (budget:(∑i:Fin L.length,(residual L i-(V i).card))=B) (mass:B+5+z=(staircase k).card+o)
    (enough:o≤z) (regular:Cut.CyclicRegularLevel k)
    (σ ν:YoungDiagram) (S:SomeSign σ ν) (room:2*σ.colLen 0≤k+1)
    (hs:σ.colLen 0≤D) (h:(staircase k).colLen 0≤D) (full:(hAdd (staircase k) σ).colLen 0≤D) :
    let τ:=columnShape (restoreBottom (z-o) (dummyLoads L V))
    ∀p,Masked (bottomLetters k D) (hAdd (staircase k) σ) (hAdd τ ν) p:=by
  let τ:=columnShape (restoreBottom (z-o) (dummyLoads L V))
  obtain ⟨degr,reg,_⟩:=actual_dummy_shape L V two sat budget mass enough
  let t:=canonicalTableau τ degr
  exact enlarged_bottom_packet h le_rfl hs room full t (regular τ reg t) S

#print axioms genuine_designated_column
#print axioms signed_bottom_from_packing
end
end KiwiLean.S0047.ShortTail.Greedy
