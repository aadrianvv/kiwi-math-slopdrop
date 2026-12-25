import KiwiLean.S0047.EnlargedTwelveHighPlacements
import KiwiLean.S0047.EnlargedHallPhysicalColumns

/-! Read an integral matrix as a sequence of actual
Littlewood–Richardson tableaux with one-row weights. Every update
takes place on the initial set of physical slots. -/
namespace KiwiLean.S0047.TwelveResidual
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ColumnLR Shape Finset

def Pieri (α β : YoungDiagram) (k : ℕ) : Prop :=
  Nonempty (TauCeti.LRTableau α β (rect 1 k))

def PieriChain (α β : YoungDiagram) (ds : List ℕ) : Prop :=
  ∃ path : ℕ → YoungDiagram, path 0 = α ∧ path ds.length = β ∧
    ∀ i : Fin ds.length, Pieri (path i.val) (path (i.val+1)) (ds.get i)

theorem one_strip {w k : ℕ} (a b : Fin w → ℕ) (bound : ∀ j, b j ≤ 1) (mass : ∑ j, b j = k) :
    Pieri (layout a) (layout (fun j => a j+b j)) k := by
  have H := column_lr (joint a b)
  rw [joint_left,joint_out,joint_right,layout_ones b bound,mass] at H
  exact H

theorem read_matrix {w : ℕ} (a : Fin w → ℕ) (V : ℕ → Fin w → ℕ) (ds : List ℕ)
    (bound : ∀ i j, V i j ≤ 1) (mass : ∀ i : Fin ds.length, ∑ j, V i.val j = ds.get i) :
    PieriChain (layout a) (layout (fun j => a j+blockLoad V 0 ds.length j)) ds := by
  let z (i : ℕ) := fun j => a j+blockLoad V 0 i j
  refine ⟨fun i => layout (z i),by simp [z,blockLoad],rfl,?_⟩
  intro i
  have E : z (i.val+1) = fun j => z i.val j+V i.val j := by
    funext j
    simp [z,blockLoad,sum_range_succ,Nat.add_assoc]
  change Pieri (layout (z i.val)) (layout (z (i.val+1))) (ds.get i)
  rw [E]
  exact one_strip (z i.val) (V i.val) (bound _) (mass i)

def token {w : ℕ} (r : ℕ) (j : Fin (w+1)) : ℕ := if j = 0 then r%2 else 0

theorem parity_strip {w : ℕ} (a : Fin (w+1) → ℕ) (r : ℕ) :
    Pieri (layout a) (layout (fun j => a j+token r j)) (r%2) := by
  apply one_strip a (token r)
  · intro j;unfold token;split <;> omega
  · simp [token]

#print axioms read_matrix
#print axioms parity_strip
end
end KiwiLean.S0047.TwelveResidual
