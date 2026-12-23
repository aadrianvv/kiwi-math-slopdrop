import KiwiLean.S0007.CorridorFinalMargins
import KiwiLean.S0007.SealedCorridorPath

/-! Exact graph recognition from the sealed corridor of a true maximizer.
Neither the graph's shape, the two local switch inequalities, nor the
existence of a third-party comparator is assumed. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {s t : V}

/-- A sealed corridor in the fixed-vertex maximizing graph must span and
be bare; no arbitrary residual vertex or extra terminal edge survives. -/
theorem sealed_corridor_spanning_bare (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 10^40≤Fintype.card V) (q : ℝ) (hq : (Fintype.card V:ℝ)=q^4)
    (A B : Finset V) (p : G.Walk s t) (h : SealedCorridorData G q A B p) :
    (A∪corridorInterior p)∪B=univ ∧ G=corridorSupportGraph A B p := by
  let m := p.length-2
  have hD : p.length=m+2 := by dsimp [m];have := h.length_three;omega
  have Ts : (q^2)^2=(Fintype.card V:ℝ) := by rw [hq];ring
  have npos := Nat.cast_nonneg (α:=ℝ) (Fintype.card V)
  have sizeA : (Fintype.card V:ℝ)/4≤A.card := by linarith only [h.left_large,npos]
  have sizeB : (Fintype.card V:ℝ)/4≤B.card := by linarith only [h.right_large,npos]
  have margin := actual_corridor_switch_margins hG A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD h.length_three (q^2) (sq_nonneg _) Ts hn sizeA sizeB h.omitted_le
    h.left_outsiders h.right_outsiders
  have cover := actual_maximizer_no_omissions hG x hm A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD margin.1
  have e0 : ((A∪corridorInterior p)∪B)ᶜ.card=0 := by simp [cover]
  have cover' : (B∪corridorInterior p.reverse)∪A=univ := by
    simpa only [corridor_interior_reverse,Finset.union_assoc,Finset.union_comm,Finset.union_left_comm] using cover
  have e0' : ((B∪corridorInterior p.reverse)∪A)ᶜ.card=0 := by simp [cover']
  have min' (b) (hb : b∈B) (a) (ha : a∈A) : p.reverse.length≤G.dist b a := by
    rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm];exact h.minimal a ha b hb
  have rev := actual_corridor_switch_margins hG B A p.reverse h.right_mem h.left_mem h.right_clique
    h.left_clique min' m (by simpa only [SimpleGraph.Walk.length_reverse] using hD)
    (by simpa only [SimpleGraph.Walk.length_reverse] using h.length_three) (q^2) (sq_nonneg _) Ts
    hn sizeB sizeA (by rw [e0',Nat.cast_zero];exact mul_nonneg (by norm_num) (sq_nonneg q)) h.right_outsiders h.left_outsiders
  exact ⟨cover,actual_maximizer_no_extra_attachment hG x hm A B p h.left_mem h.right_mem h.left_clique
    h.right_clique h.minimal m hD h.length_three cover (margin.2 e0) (rev.2 e0')⟩

#print axioms sealed_corridor_spanning_bare
end
end KiwiLean.S0007
