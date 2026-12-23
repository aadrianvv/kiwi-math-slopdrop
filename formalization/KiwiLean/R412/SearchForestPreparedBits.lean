import KiwiLean.R412.SearchForestAugmentedTables
import KiwiLean.R412.SearchForestBitCharge
import KiwiLean.R412.SearchForestAddresses

/-! A single binary-word budget for the *physical* input representation:
the guessed hair owner table, input graph cells, tree and arithmetic work,
and actual tagged vertex addresses. Exponents are independent of n, the
input connected graph and the guessed owner word. -/
set_option autoImplicit false
open SimpleGraph
namespace KiwiLean.R412.Routing.Diagram.Search.ForestMeter
open Stretch.Cone.Run Stretch
def rowWidth (h m:ℕ) := storageWidth m+forestCost m (4*m^2+5*m+12)+(m+2)^4+5*h+32
theorem row_width_growth (h:ℕ) : VisitGrowth (id:ℕ→ℕ) (rowWidth h) := by
  have hn:=VisitGrowth.self (id:ℕ→ℕ)
  have hc:=(((VisitGrowth.const 4).mul (hn.pow 2)).add ((VisitGrowth.const 5).mul hn)).add (VisitGrowth.const 12)
  have hf:=storage_width_growth.add (total_growth hn hc)
  have he:=hf.add ((hn.add (VisitGrowth.const 2)).pow 4)
  exact (he.add (VisitGrowth.const (5*h))).add (VisitGrowth.const 32)
theorem augmented_primitive_words (h m:ℕ) :
    2^storageWidth m≤2^rowWidth h m ∧ forestCost m (4*m^2+5*m+12)≤2^rowWidth h m ∧
    4*m^2+5*m+12≤2^rowWidth h m ∧ m+h+4≤2^rowWidth h m := by
  let W:=rowWidth h m
  have he:W≤2^W:=Nat.lt_two_pow_self.le
  have hs:storageWidth m≤W := by unfold W rowWidth; omega
  have hf:forestCost m (4*m^2+5*m+12)≤W := by unfold W rowWidth; omega
  have hq:4*m^2+5*m+12≤(m+2)^4 := by nlinarith [Nat.zero_le (m^4),Nat.zero_le (m^3),Nat.zero_le (m^2)]
  have hm:m≤(m+2)^4 := by nlinarith [Nat.zero_le (m^4),Nat.zero_le (m^3),Nat.zero_le (m^2)]
  have hqW:4*m^2+5*m+12≤W:=by unfold W rowWidth; omega
  have hmW:m+h+4≤W:=by unfold W rowWidth; omega
  exact ⟨Nat.pow_le_pow_right (by decide) hs,hf.trans he,hqW.trans he,hmW.trans he⟩
theorem actual_row_addresses {X:Type} {h n:ℕ} (e:X↪Fin n) (b:Shape h) (m:ℕ) (hn:n≤m)
    (x:X⊕b.Nodes) : (vertexKey e b x).1≤2^rowWidth h m ∧ (vertexKey e b x).2≤2^rowWidth h m := by
  have v:=vertexKey_width e b x; have w:=(augmented_primitive_words h m).2.2.2
  omega
theorem all_emitted_row_bit_charge (h d:ℕ) : ∃K:ℕ,∀ {X:Type} [Fintype X] [DecidableEq X] (b:Shape h)
    (rows:List ((X×X)×Bool)) (xs:List X) (o:X) (G:SimpleGraph X) (ps:List (b.Nodes×X))
    (u v:b.Seams→X), ps∈(writtenWords xs ((Executable.stock h).nodes b)).1 →
    (∀x,x∈xs)→xs.Nodup → rows.length≤Fintype.card X^2→
    Represents (edgeVal (rowEdge rows)) G→G.Connected→2≤Fintype.card X→
    let a:=rawRowForest b rows ps xs o; let c:b.Clues X:=(pegFun o ps,u,v)
    a.1=Shape.PreparedRow.rowRecords (b:=b) (g:=edgeVal (rowEdge rows)) (xs:=xs) (c:=c) o ∧
    a.2*(rowWidth h (Fintype.card (b.Points (X:=X)))+2)^d≤(Fintype.card X+2)^K := by
  obtain ⟨k,hk⟩:=every_emitted_peg_word h
  obtain ⟨l,hl⟩:=((row_width_growth h).add (VisitGrowth.const 2)).pow d
  refine ⟨k+(4*h+2)*l,?_⟩
  intro X _ _ b rows xs o G ps u v hp hv hx hrows H hg hn
  have p:=hk b rows xs o G ps u v hp hv hx hrows H hg hn
  let n:=Fintype.card X; let m:=Fintype.card (b.Points (X:=X))
  have hm:m+2≤(n+2)^(4*h+2) :=
    (Nat.add_le_add_right (augmented_size b X) 2).trans (add_independent_size _ _)
  have hw:(rowWidth h m+2)^d≤(n+2)^((4*h+2)*l) := by
    rw [pow_mul]; exact (hl m).trans (Nat.pow_le_pow_left hm _)
  exact ⟨p.1,(Nat.mul_le_mul p.2 hw).trans_eq (pow_add ..).symm⟩
#print axioms row_width_growth
#print axioms augmented_primitive_words
#print axioms actual_row_addresses
#print axioms all_emitted_row_bit_charge
end KiwiLean.R412.Routing.Diagram.Search.ForestMeter

