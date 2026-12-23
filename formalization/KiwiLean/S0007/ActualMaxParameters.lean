import KiwiLean.S0007.BarbellObjective
import KiwiLean.S0007.MaximizerBestCut
import KiwiLean.S0007.CorridorActualIsometry

/-! Passing from the exact graph switch conclusion to the forced integer
orders in the recognized graph itself. The competitors range over the
original vertex type, not a numerically equally large graph class. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/-- A genuine global maximizer with a realized barbell value beats *every*
parameter triple on its own vertex type, even if the vertex type is not `Fin n`. -/
theorem realized_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (a b I : ℕ) (ha : 0<a) (hb : 0<b)
    (hsize : a+b+I=Fintype.card V) (hn : 1000000≤Fintype.card V)
    (hval : randomTarget (ofGraph G hc) x=objective a b I) (hm : IsGlobalKemenyMaximizer G hc x) :
    a=b ∧ a=(Fintype.card V+1)/3 := by
  classical
  suffices hx : BarbellMax a b I by
    simpa only [hsize] using maximizing_parameters_eventual a b I ha hb (by omega) hx
  intro u v J hu hv hcomp
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  let n := (u+1)+(v+1)+J
  have en : Fintype.card V=n := by dsimp [n]; omega
  let e : V≃Fin n := (Fintype.equivFin V).trans (finCongr en)
  let : Nontrivial (Fin n) := ⟨⟨e (Classical.choose (exists_pair_ne V)),
    e (Classical.choose (Classical.choose_spec (exists_pair_ne V))),
    fun eq ↦ (Classical.choose_spec (Classical.choose_spec (exists_pair_ne V))) (e.injective eq)⟩⟩
  obtain ⟨H,dH,hH,hK⟩ := barbell_parameter_realization u v J
  let : DecidableRel H.Adj := dH
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let iso : T ≃g H := SimpleGraph.Iso.comap e H
  have ht := iso.connected_iff.mpr hH
  calc _ = randomTarget (@ofGraph _ _ _ H dH hH) (e x) := by simpa only [Nat.cast_succ] using (hK (e x)).symm
       _ = randomTarget (@ofGraph _ _ _ T dT ht) x := (randomTarget_graphIso T H ht hH iso x (e x)).symm
       _ ≤ randomTarget (ofGraph G hc) x := hm T dT ht
       _ = _ := hval

/-- The selected spanning bare corridor on the true graph has exactly the
optimal two clique orders, and its Kemeny constant equals the actual
polynomial value for its orders and its number of genuine interior vertices. -/
theorem bare_spanning_maximizer_parameters (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (x : V) (hm : IsGlobalKemenyMaximizer G hG x)
    (hn : 1000000≤Fintype.card V) (A B : Finset V) {s t : V} (p : G.Walk s t)
    (hs : s∈A) (ht : t∈B) (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hcov : G=corridorSupportGraph A B p) :
    A.card=B.card ∧ A.card=(Fintype.card V+1)/3 ∧
      A.card+B.card+(m+1)=Fintype.card V ∧
        randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m:ℝ)+1) := by
  classical
  let s' : A := ⟨s,hs⟩
  let t' : B := ⟨t,ht⟩
  let L := (A ⊕ Fin (m+1))⊕B
  let : Nontrivial L := ⟨⟨.inl (.inl s'),.inr t',by simp⟩⟩
  obtain ⟨iso,_,hval⟩ := actual_spanning_barbell_isomorphism hG A B p hs ht hsC htC hmin m hD hU hcov
  have hcard : A.card+B.card+(m+1)=Fintype.card V := by
    have he := Fintype.card_congr iso.toEquiv
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using he
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨s,hs⟩).ne'
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨t,ht⟩).ne'
  obtain ⟨e,_,_,_,ce⟩ := corridor_joined_standard_labels A B s' t' a b m ha hb
  let J := corridorJoined A B s' t' m
  let u : L := .inl (.inl s')
  let S := (Fin (a+1)⊕Fin (m+1))⊕Fin (b+1)
  let : Nontrivial S := ⟨⟨.inl (.inl 0),.inr 0,by simp⟩⟩
  have W := randomTarget_equiv_conductance J (positiveBarbell a b m) e ce u (e u)
  have obj : randomTarget (ofGraph G hG) x=objective (A.card:ℝ) (B.card:ℝ) ((m+1:ℕ):ℝ) := by
    rw [← hval u x]
    refine W.trans ?_
    rw [ha,hb]; simpa only [Nat.cast_succ] using positive_barbell_objective a b m (e u)
  obtain ⟨c,d⟩ := realized_maximizer_parameters G hG x A.card B.card (m+1)
    (Finset.card_pos.mpr ⟨s,hs⟩) (Finset.card_pos.mpr ⟨t,ht⟩) hcard hn obj hm
  exact ⟨c,d,hcard,by simpa only [Nat.cast_succ] using obj⟩

#print axioms bare_spanning_maximizer_parameters
end
end KiwiLean.S0007
