import KiwiLean.S0047.Middle27SignedPacketKernel
namespace KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
noncomputable section
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape
inductive Instruction where
  | leaf (id : ℕ)
  | join (proof : Step)
  deriving Inhabited, DecidableEq

abbrev Cell := Row × Instruction

def validCell (T : ℕ → Cell) (L : ℕ → Row) (M i : ℕ) : Bool :=
  match (T i).2 with
  | .leaf j => decide (j < M ∧ (T i).1 = L j)
  | .join h => decide (h.left < i ∧ h.right < i ∧ Fits (T h.left).1 (T h.right).1 (T i).1 h)

/-- The only representation-theoretic hypotheses in a checked table are the
explicit original signed leaves. Other checks validate the actual Young-row
orientations, column permutation, and exact flip sign. -/
theorem cells_sound {M N : ℕ} (T : ℕ → Cell) (L : ℕ → Row)
    (leaves : ∀ j<M,(L j).Real) (good : ∀ i<N,validCell T L M i = true) :
    ∀ i<N,(T i).1.Real := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro bound
    have H := good i bound
    cases t : (T i).2 with
    | leaf j =>
      rw [validCell,t] at H
      obtain ⟨a,b⟩ := of_decide_eq_true H
      rw [b]
      exact leaves j a
    | join h =>
      rw [validCell,t] at H
      obtain ⟨a,b,f⟩ := of_decide_eq_true H
      exact fits_sound f (ih _ a (lt_trans a bound)) (ih _ b (lt_trans b bound))

def block (W N o : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range W).all (fun j => if o*W+j < N then f (o*W+j) else true)

theorem blocks_cover {W N B : ℕ} (pos : 0<W) (size : N ≤ B*W) (f : ℕ→Bool)
    (ok : ∀ j : Fin B, block W N j.val f = true) : ∀ i<N,f i=true := by
  intro i hi
  have div : i/W<B := (Nat.div_lt_iff_lt_mul pos).mpr (hi.trans_le size)
  have rem : i%W<W := Nat.mod_lt _ pos
  have M := List.all_eq_true.mp (ok ⟨i/W,div⟩) (i%W) (List.mem_range.mpr rem)
  have E : i/W*W+i%W = i := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i W
  simpa only [E,ite_eq_left hi] using M

#print axioms cells_sound
#print axioms blocks_cover
end
end KiwiLean.S0047.FiniteCore.Slim27.SignedPacket
