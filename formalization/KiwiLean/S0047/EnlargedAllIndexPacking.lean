import KiwiLean.S0047.EnlargedHighAlternative
import KiwiLean.S0047.EnlargedMediumTarget

/-! The two literal allocation proofs cover the entire enlarged-paper range.
The alternative is expressed using the actual first two reserved columns,
not arbitrary capacities chosen after the partition has been given. -/
namespace KiwiLean.S0047.ShortTail
noncomputable section
open OAI.Saxl Finset Greedy
open scoped BigOperators

def DirectPacking (m k r h₁ h₂:ℕ) (μ:YoungDiagram) (pre:List ℕ):Prop :=
  let c:=Demand.palette m k r
  let l:=μ.transpose.rowLens.drop 8;let tail:=skipColumn l (paritySkip r)
  let top:=(h₁-3)::(h₂-2)::pre
    ∃ B:ℕ,B+5+deleted r l=(staircase k).card+r%2 ∧
      ∃ ys : List ℕ, Fits ys (tail.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
        (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
        let L:=(top++tail).zip (List.replicate top.length 0++ys)
        ∃ V:Fin L.length→Finset (Fin c.length),(∀i,(univ.filter (fun j=>i∈V j)).card=c.get i) ∧
          (∀j,(V j).card≤residual L j) ∧ (∀j∈occupied L,(V j).card=residual L j) ∧
          (∑j,(residual L j-(V j).card))=B

theorem all_index_dense_or_band {m r h₁ h₂:ℕ} (μ:YoungDiagram) (lo:22≤m) (R:r≤Medium.radius m)
    (area:μ.card=(staircase m).card+2*r)
    (pre:List ℕ) (leading:μ.transpose.rowLens.take 8=h₁::h₂::pre) (one:3≤h₁) (two:2≤h₂) :
    r≤bigPairRoom ((h₁-3)::(h₂-2)::pre) ∨ ∃k:ℕ,8≤k ∧ k≤m-2 ∧ DirectPacking m k r h₁ h₂ μ pre:=by
  rcases two_reserved_gate μ pre leading one two with B|small
  · exact Or.inl B
  · right
    by_cases medium:m≤100
    · have G:=Medium.every_parameter lo medium R
      have K:8≤Medium.bottom m ∧ Medium.bottom m≤m-2:=by
        simp only [Medium.good,Bool.and_eq_true,decide_eq_true_eq] at G;tauto
      exact ⟨_,K.1,K.2,Medium.medium_target μ lo medium R area small pre leading one two⟩
    · have R3:2*r≤3*m+4:=by unfold Medium.radius at R;split at R <;>omega
      exact ⟨m/4,by omega,by omega,dense_target μ (by omega) R3 area small pre leading one two⟩

#print axioms all_index_dense_or_band
end
end KiwiLean.S0047.ShortTail
