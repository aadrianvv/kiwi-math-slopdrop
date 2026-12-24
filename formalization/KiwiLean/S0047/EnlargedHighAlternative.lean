import KiwiLean.S0047.EnlargedHighTarget

/-! The two alternatives in the direct construction are now chosen from
the desired Young diagram itself. Three cells in its first column and
two in its second are kept unspent in *both* alternatives. The branch
with a large two-packet quota is passed to the band theorem separately;
this lemma does not assume the refined target is already an occurrence. -/
namespace KiwiLean.S0047.ShortTail.Greedy
noncomputable section
open OAI.Saxl Finset
open scoped BigOperators

def pairsOverFour (x:ℕ) := (x-4)/2
def bigPairRoom (l:List ℕ):ℕ:=(l.map pairsOverFour).sum
lemma excess_bound (l:List ℕ) : l.sum≤2*bigPairRoom l+5*l.length:=by
  induction l with
  | nil=>simp [bigPairRoom]
  | cons a l ih=>
    change a+l.sum≤2*(pairsOverFour a+bigPairRoom l)+5*(l.length+1)
    have one:a≤2*pairsOverFour a+5:=by dsimp [pairsOverFour];omega
    omega

theorem two_reserved_gate (μ:YoungDiagram) {r h₁ h₂:ℕ} (pre:List ℕ)
    (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    r≤bigPairRoom ((h₁-3)::(h₂-2)::pre) ∨ (μ.transpose.rowLens.take 8).sum≤2*r+43:=by
  let L:=(h₁-3)::(h₂-2)::pre
  by_cases e:r≤bigPairRoom L
  · exact Or.inl e
  · right
    have le:(μ.transpose.rowLens.take 8).length≤8:=by rw [List.length_take];omega
    rw [leading] at le ⊢
    change pre.length+1+1≤8 at le
    have base:=excess_bound L
    change (h₁-3+(h₂-2+pre.sum))≤2*bigPairRoom L+5*(pre.length+1+1) at base
    change h₁+(h₂+pre.sum)≤2*r+43;omega

theorem dense_or_band {m r h₁ h₂:ℕ} (μ:YoungDiagram) (hm:101≤m) (R:2*r≤3*m+4)
    (area:μ.card=(staircase m).card+2*r)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    r≤bigPairRoom ((h₁-3)::(h₂-2)::pre) ∨ (let k:=m/4;let c:=Demand.palette m k r
    let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
    let top:=(h₁-3)::(h₂-2)::pre
    ∃ B:ℕ,B+5+deleted r l=(staircase k).card+r%2 ∧
      ∃ ys : List ℕ, Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        let L:=(top++tail).zip (List.replicate top.length 0++ys)
        ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
          (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
          (∑j,(residual L j-(V j).card))=B) :=by
  rcases two_reserved_gate μ pre leading one two with B|small
  · exact Or.inl B
  · exact Or.inr (dense_target μ hm R area small pre leading one two)

#print axioms dense_or_band
end
end KiwiLean.S0047.ShortTail.Greedy
