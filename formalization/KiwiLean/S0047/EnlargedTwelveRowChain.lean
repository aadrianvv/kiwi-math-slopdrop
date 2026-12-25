import KiwiLean.S0047.EnlargedTwelveColumnChain
import KiwiLean.S0047.EnlargedTwistedHall
import KiwiLean.S0047.EnlargedTwistedRestore

/-! The two Hall matrices for the five-row case give successive chains
of Littlewood–Richardson tableaux ending at the transposed target. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape Shape.ArmPacket ShortTail Greedy Finset

def RowChain (μ : YoungDiagram) (r : ℕ) : Prop :=
  ∃ υ α β : YoungDiagram, ArmTarget r υ ∧
    PieriChain (hAdd (rect 6 1) υ) α (Demand.marked 12 r) ∧
    PieriChain α β (Demand.other 12) ∧ Pieri β μ.transpose (r%2)

theorem row_chain {μ : YoungDiagram} {r : ℕ} (H : packedRows μ r) : RowChain μ r := by
  obtain ⟨f,b,c,q,v,l,ys,rows,six,pos,F,M,cap,P,U,V,demU,demV,_,fill⟩ := H
  let w := (f-6)::b::c::q::remain l ys
  let bot := fun j : Fin w.length => (lowShort ys).getD j.val 0
  let a : Fin (w.length+1) → ℕ := Fin.cases 0 bot
  let b₁ := fun j => a j+blockLoad (optionBits U) 0 (Demand.marked 12 r).length j
  let b₂ := fun j => b₁ j+blockLoad (optionBits V) 0 (Demand.other 12).length j
  obtain ⟨restore,short⟩ := low_restore μ l ys rows six F
  have E : layout a = hAdd (rect 6 1) (columnShape ys) := by
    rw [pile_short ys cap]
    exact short.trans (low_short_shape ys cap)
  refine ⟨columnShape ys,layout b₁,layout b₂,?_,?_,?_,?_⟩
  · exact ⟨(columnShape_card _).trans M,columnShape_height ys 4 cap,ys,rfl,M,cap,P⟩
  · rw [←E]
    exact read_matrix a (optionBits U) _ (option_bits_bound U)
      (fun i => (option_bits_mass U i).trans (demU i))
  · exact read_matrix b₁ (optionBits V) _ (option_bits_bound V)
      (fun i => (option_bits_mass V i).trans (demV i))
  · have total (j : Fin (w.length+1)) :
        b₂ j = a j + (finSuccEquiv w.length j).elim (v-r%2) w.get := by
      unfold b₂ b₁
      rw [option_bits_total,option_bits_total,Nat.add_assoc,fill]
    have sum : (fun j => b₂ j+token r j) = Fin.cases v (fun j : Fin w.length => w.get j+bot j) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [total,finSuccEquiv_zero];simp [token,a];omega
      · rw [total,finSuccEquiv_succ];simp [token,a,Nat.add_comm]
    have Q := parity_strip b₂ r
    rw [sum,restore] at Q
    exact Q

theorem high_tableaux {n : ℕ} (hn : 65 ≤ n) (hm : parityIndex n = 12)
    {μ : YoungDiagram} (t : Tableau n μ) (H : (2,0) ∈ μ) (N : (1,1) ∈ μ)
    (high : 2*parityIndex n+4 ≤ rowPrefix μ 4) :
    MarkedLayout μ (armRadius n) ∨ ColumnChain μ (armRadius n) ∨ RowChain μ (armRadius n) := by
  obtain T|D|W := high_placements hn hm t H N high
  · exact Or.inl T
  · exact Or.inr (Or.inl (column_chain D))
  · exact Or.inr (Or.inr (row_chain W))

#print axioms row_chain
#print axioms high_tableaux
end
end KiwiLean.S0047.TwelveResidual
