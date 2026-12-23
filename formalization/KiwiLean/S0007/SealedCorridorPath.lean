import KiwiLean.S0007.MaximizerTwoCorePath

/-! Passing from the selected coarse fibers to their sealed cliques only
costs two steps of path length and the two pruned seed losses. All
vertices and both paths are in the same original graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The sealed endpoints and the *new* shortest path are exactly the
objects that enter the residual-edge and spanning switches. -/
structure SealedCorridorData (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : ℝ) (A B : Finset V) {a b : V} (p : G.Walk a b) : Prop where
  left_mem : a∈A
  right_mem : b∈B
  left_clique : G.IsClique (A : Set V)
  right_clique : G.IsClique (B : Set V)
  endpoints_disjoint : Disjoint A B
  shortest : p.length=G.dist a b
  minimal : ∀ i∈A,∀ j∈B,p.length≤G.dist i j
  length_three : 3≤p.length
  left_large : 332*(Fintype.card V:ℝ)/1000≤A.card
  right_large : 332*(Fintype.card V:ℝ)/1000≤B.card
  left_upper : (A.card:ℝ)≤337*(Fintype.card V:ℝ)/1000
  right_upper : (B.card:ℝ)≤337*(Fintype.card V:ℝ)/1000
  omitted_le : ((((A∪corridorInterior p)∪B)ᶜ.card):ℝ)≤4260*q^2
  left_outsiders : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*q^2⌉₊
  right_outsiders : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*q^2⌉₊
  partition : ((A∪corridorInterior p)∪B)ᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V

/-- Only use the two pruning-and-sealing conclusions and the old physical
path. No extremal assumption and no guessed new corridor appear here. -/
theorem splice_sealed_corridor [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {q : ℝ} {h : ℕ} (hq : 10^10≤q) (hn : (Fintype.card V:ℝ)=q^4)
    {L : Finset (heavyGraph G h).ConnectedComponent} {α β : (heavyGraph G h).ConnectedComponent}
    {u v : V} {p : G.Walk u v} (old : PhysicalCorePath G hc q h L α β p)
    (P Q A B : Finset V) (lp : P⊆clusterFiber G h α) (rp : Q⊆clusterFiber G h β)
    (lprune : ((clusterFiber G h α).card:ℝ)-P.card≤1800*q^2)
    (rprune : ((clusterFiber G h β).card:ℝ)-Q.card≤1800*q^2)
    (lsub : P⊆A) (rsub : Q⊆B) (lc : G.IsClique (A : Set V)) (rc : G.IsClique (B : Set V))
    (lnear : ∀ i∈P,∀ j∈A,G.dist i j≤1) (rnear : ∀ i∈Q,∀ j∈B,G.dist i j≤1)
    (lout : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*q^2⌉₊)
    (rout : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*q^2⌉₊) :
    ∃ (a b : V) (w : G.Walk a b),p.length≤w.length+2 ∧ SealedCorridorData G q A B w := by
  classical
  let n : ℝ := Fintype.card V
  let C := clusterFiber G h α
  let D := clusterFiber G h β
  let E := ((C∪D)∪corridorInterior p)ᶜ
  have qp : 0<q := by linarith only [hq]
  have big : 2000000≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have rel : n=q^4 := hn
  have small : 1800*q^2≤9*n/10000 := by
    have H := mul_le_mul_of_nonneg_right big (sq_nonneg q)
    rw [rel];nlinarith only [H]
  have nlarge : 10000≤n := by rw [rel];nlinarith only [sq_nonneg (q^2-1),big]
  have oldA : 3329*n/10000≤(C.card:ℝ) := by change _≤((clusterFiber G h α).card:ℝ); rw [old.left_card];exact old.pair.left_size_lower
  have oldB : 3329*n/10000≤(D.card:ℝ) := by change _≤((clusterFiber G h β).card:ℝ); rw [old.right_card];exact old.pair.right_size_lower
  change (C.card:ℝ)-P.card≤1800*q^2 at lprune
  change (D.card:ℝ)-Q.card≤1800*q^2 at rprune
  have Pl : 332*n/1000≤P.card := by linarith only [oldA,lprune,small]
  have Ql : 332*n/1000≤Q.card := by linarith only [oldB,rprune,small]
  have pA : (P.card:ℝ)≤A.card := by exact_mod_cast card_le_card lsub
  have pB : (Q.card:ℝ)≤B.card := by exact_mod_cast card_le_card rsub
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<P.card by exact_mod_cast (show (0:ℝ)<P.card by linarith only [Pl,nlarge]))
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<Q.card by exact_mod_cast (show (0:ℝ)<Q.card by linarith only [Ql,nlarge]))
  have non : (A ×ˢ B).Nonempty := ⟨(i,j),Finset.mem_product.mpr ⟨lsub hi,rsub hj⟩⟩
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image (A ×ˢ B) (fun z : V×V ↦ G.dist z.1 z.2) non
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨w,_,hw⟩ := hc.exists_path_of_dist z.1 z.2
  have mn (x) (hx : x∈A) (y) (hy : y∈B) : w.length≤G.dist x y := by
    rw [hw]; exact hmin (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)
  have l := lnear i hi z.1 ha
  have r := rnear j hj z.2 hb
  have tr₁ := hc.dist_triangle (u:=i) (v:=z.1) (w:=j)
  have tr₂ := hc.dist_triangle (u:=z.1) (v:=z.2) (w:=j)
  have pd := old.minimal i (lp hi) j (rp hj)
  rw [SimpleGraph.dist_comm (G:=G) (u:=z.2) (v:=j)] at tr₂
  have ld : p.length≤w.length+2 := by omega
  have od : 332*n/1000≤p.length := old.length_lower
  have olen : 5≤p.length := by exact_mod_cast (show (5:ℝ)≤p.length by linarith only [od,nlarge])
  have wlen : 3≤w.length := by omega
  obtain ⟨dis,_,_,nwcount⟩ := actual_corridor_partition A B w ha hb mn (by omega)
  let F := ((A∪corridorInterior w)∪B)ᶜ
  have eqF : ((A∪B)∪corridorInterior w)ᶜ=F := by dsimp only [F]; rw [union_right_comm]
  rw [eqF] at nwcount
  have oldcount : E.card+C.card+D.card+(p.length-1)=Fintype.card V := old.count
  have orr : (E.card:ℝ)+C.card+D.card+((p.length:ℝ)-1)=n := by
    have h' := congrArg (fun z : ℕ ↦ (z:ℝ)) oldcount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤p.length by omega),Nat.cast_one] using h'
  have nrr : (F.card:ℝ)+A.card+B.card+((w.length:ℝ)-1)=n := by
    have h' := congrArg (fun z : ℕ ↦ (z:ℝ)) nwcount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤w.length by omega),Nat.cast_one] using h'
  have ldR : (p.length:ℝ)≤w.length+2 := by exact_mod_cast ld
  have oldO : (E.card:ℝ)≤655*q^2 := old.omitted_le
  have newO : (F.card:ℝ)≤4260*q^2 := by linarith only [oldO,orr,nrr,lprune,rprune,pA,pB,ldR,big]
  have lowA := Pl.trans pA
  have lowB := Ql.trans pB
  have zp : (0:ℝ)≤F.card := Nat.cast_nonneg _
  have capA : (A.card:ℝ)≤337*n/1000 := by linarith only [nrr,zp,od,ldR,lowB,nlarge]
  have capB : (B.card:ℝ)≤337*n/1000 := by linarith only [nrr,zp,od,ldR,lowA,nlarge]
  refine ⟨z.1,z.2,w,ld,?_⟩
  exact {
    left_mem := ha
    right_mem := hb
    left_clique := lc
    right_clique := rc
    endpoints_disjoint := dis
    shortest := hw
    minimal := mn
    length_three := wlen
    left_large := lowA
    right_large := lowB
    left_upper := capA
    right_upper := capB
    omitted_le := newO
    left_outsiders := lout
    right_outsiders := rout
    partition := nwcount }

#print axioms splice_sealed_corridor
end
end KiwiLean.S0007
