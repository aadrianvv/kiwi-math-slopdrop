import KiwiLean.S0007.CorridorActualVolume
import KiwiLean.S0007.CorridorCertificate
import KiwiLean.S0007.MaximizerBestCut

/-! The two electrical switches on the *original* fixed vertex set. The
first edge of the shortest clique-to-clique corridor is the cut, not an
extra edge joining two artificially isolated cliques. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

abbrev corridorRight (B : Finset V) (b : B) (m : ℕ) :=
  unitJoin (corridorMiddle m) (occupiedClique B b) (Fin.last m) b
abbrev corridorSplit (A B : Finset V) (a : A) (b : B) (m : ℕ) :=
  unitJoin (occupiedClique A a) (corridorRight B b m) a (.inl 0)

def InsertionMargin [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (a : A) (b : B) (m k : ℕ) : Prop :=
  let J := corridorSplit A B a b m
  let L := leftVertices A (Fin (m+1)⊕B)
  let r := (k:ℝ)
  r*(massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ-2*randomTarget J (.inl a)) >
    (Fintype.card V:ℝ)*(volume (ofGraph G hG)-volume J)*(volume J+2*r)
def DuplicateMargin [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (a : A) (b : B) (m : ℕ) : Prop :=
  let J := corridorSplit A B a b m
  let L := leftVertices A (Fin (m+1)⊕B)
  (Fintype.card V:ℝ)*(volume (ofGraph G hG)-volume J) <
    ((1/3:ℝ)*massOn (degreeMass J) L*massOn (degreeMass J) Lᶜ)/volume (ofGraph G hG)

section Transport
variable {W : Type*} [Fintype W] [DecidableEq W]
omit [Nontrivial V] in
lemma electrical_volume_equiv_conductance (A : Network V) (B : Network W) (e : V≃W)
    (h : ∀ i j,A.c i j=B.c (e i) (e j)) : volume A=volume B := by
  change (∑i,∑j,A.c i j)=∑i,∑j,B.c i j
  simp_rw [h]
  calc
    _ = ∑i,∑j,B.c (e i) j := Finset.sum_congr rfl fun i _ ↦ e.sum_comp (B.c (e i))
    _ = _ := e.sum_comp (fun i ↦ ∑j,B.c i j)

omit [Nontrivial V] in
lemma electrical_volume_graphIso (G : SimpleGraph V) (T : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel T.Adj] (hG : G.Connected) (hT : T.Connected)
    (e : G≃g T) : volume (ofGraph G hG)=volume (ofGraph T hT) := by
  apply electrical_volume_equiv_conductance _ _ e.toEquiv
  intro i j
  change (if G.Adj i j then (1:ℝ) else 0)=(if T.Adj (e i) (e j) then 1 else 0)
  simp only [e.map_adj_iff]

/-- Pull a competitor back to the fixed type, preserving its actual
transition network and K. The global maximum is never applied to a graph
on any other vertex set. -/
theorem same_type_maximizer_bounds_equiv [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (H : SimpleGraph W) [DecidableRel H.Adj] (hH : H.Connected) (e : V≃W) (y : W) :
    randomTarget (ofGraph H hH) y≤randomTarget (ofGraph G hG) x := by
  classical
  let : Nontrivial W := e.symm.nontrivial
  let T := H.comap e
  let dT : DecidableRel T.Adj := Classical.decRel _
  let : DecidableRel T.Adj := dT
  let eg : T≃g H := SimpleGraph.Iso.comap e H
  have ht := eg.connected_iff.mpr hH
  exact (randomTarget_graphIso T H ht hH eg x y).symm.trans_le (hm T dT ht)
end Transport

omit [Fintype V] [Nontrivial V] in
private lemma occupied_simple (A : Finset V) (a : A) : SimpleUnit (occupiedClique A a) := by
  let : Nonempty A := ⟨a⟩
  exact simpleUnit_ofGraph (⊤ : SimpleGraph A) SimpleGraph.connected_top

omit [Fintype V] [Nontrivial V] in
private lemma corridor_right_simple (B : Finset V) (b : B) (m : ℕ) :
    SimpleUnit (corridorRight B b m) :=
  simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ _) (occupied_simple B b)

/-- A positive number of genuine omitted vertices and the scalar insertion
margin contradict maximality among all connected graphs on V itself. -/
theorem actual_maximizer_no_omissions [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hb : let k:=((A∪corridorInterior p)∪B)ᶜ.card
      0<k → InsertionMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m k) :
    (A∪corridorInterior p)∪B=univ := by
  classical
  let U := (A∪corridorInterior p)∪B
  have enough : Uᶜ.card=0 → U=univ := fun h ↦
    (Finset.compl_eq_empty_iff U).mp (Finset.card_eq_zero.mp h)
  apply enough
  cases hk : Uᶜ.card with
  | zero => rfl
  | succ k =>
    exfalso
    obtain ⟨e,_,hinc⟩ := actual_first_edge_finite_omissions A B p hs ht hAC hBC hmin m k hD hk
    let a : A := ⟨s,hs⟩
    let b : B := ⟨t,ht⟩
    let W := Fin (m+1)⊕B
    let J := corridorSplit A B a b m
    let N := G.comap e
    let iso : N≃g G := SimpleGraph.Iso.comap e G
    have hg := iso.connected_iff.mpr hG
    let : Nontrivial ((A⊕W)⊕Fin (k+1)) := e.nontrivial
    have vol := electrical_volume_graphIso N G hg hG iso
    have cc : (Fintype.card ((A⊕W)⊕Fin (k+1)):ℝ)=(Fintype.card V:ℝ) := by
      exact_mod_cast Fintype.card_congr e
    have margin := hb (by change 0<Uᶜ.card; omega)
    change InsertionMargin hG A B a b m Uᶜ.card at margin
    rw [hk] at margin
    unfold InsertionMargin at margin
    simp only [Nat.cast_succ] at margin
    have win := exists_winning_simple_corridor (occupiedClique A a) (corridorRight B b m)
      a (.inl 0) k (occupied_simple A a) (corridor_right_simple B b m) N hg hinc
      (.inl a) (e.symm x) (by dsimp only; rw [cc,vol]; exact margin)
    obtain ⟨card,H,dH,hH,win⟩ := win
    let : DecidableRel H.Adj := dH
    let f := e.symm.trans (Fintype.equivOfCardEq card)
    have upper := same_type_maximizer_bounds_equiv hG x hm H hH f (f x)
    have equality := randomTarget_graphIso N G hg hG iso (e.symm x) x
    exact (not_lt_of_ge upper) (equality ▸ win (f x))

#print axioms electrical_volume_equiv_conductance
#print axioms same_type_maximizer_bounds_equiv
#print axioms actual_maximizer_no_omissions
end
end KiwiLean.S0007
