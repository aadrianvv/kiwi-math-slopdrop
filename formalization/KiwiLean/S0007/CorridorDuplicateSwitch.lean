import KiwiLean.S0007.CorridorMaximizerSwitch

/-! No second attachment survives the same-vertex maximizing property:
the selected bare core can itself replace the graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

omit [Nontrivial V] in
lemma add_unit_dominated_actual_pair (J N : Network V) (x y : V) (hxy : x≠y)
    (hbase : ∀ i j,J.c i j≤N.c i j) (hmiss : J.c x y=0) (hbond : N.c x y=1) :
    ∀ i j,(addUnit J x y).c i j≤N.c i j := by
  intro i j
  have hjyx := (J.symm y x).trans hmiss
  have hnyx := (N.symm y x).trans hbond
  change J.c i j+KiwiLean.S0001.Cut.cutDelta x i*KiwiLean.S0001.Cut.cutDelta y j+
    KiwiLean.S0001.Cut.cutDelta y i*KiwiLean.S0001.Cut.cutDelta x j≤N.c i j
  by_cases ix : i=x <;> by_cases iy : i=y <;> by_cases jx : j=x <;> by_cases jy : j=y <;>
    simp_all [KiwiLean.S0001.Cut.cutDelta]

omit [Fintype V] [Nontrivial V] in
lemma corridor_interior_reverse (p : G.Walk s t) : corridorInterior p.reverse=corridorInterior p := by
  ext x
  rw [mem_corridorInterior,mem_corridorInterior]
  simp only [SimpleGraph.Walk.length_reverse,SimpleGraph.Walk.getVert_reverse]
  constructor
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨p.length-i,by omega,by omega,he⟩
  · rintro ⟨i,hi,hj,he⟩
    exact ⟨p.length-i,by omega,by omega,by rwa [show p.length-(p.length-i)=i by omega]⟩

omit [Fintype V] [Nontrivial V] in
lemma corridor_split_simple (A B : Finset V) (a : A) (b : B) (m : ℕ) :
    SimpleUnit (corridorSplit A B a b m) := by
  let : Nonempty A := ⟨a⟩
  let : Nonempty B := ⟨b⟩
  exact simpleUnit_join _ _ _ _ (simpleUnit_ofGraph (⊤ : SimpleGraph A) SimpleGraph.connected_top)
    (simpleUnit_join _ _ _ _ (simpleUnit_ofGraph _ (SimpleGraph.connected_pathGraph_add_one m))
      (simpleUnit_ofGraph (⊤ : SimpleGraph B) SimpleGraph.connected_top))

/-- The selected support spans, but may have more edges in G. A second
attachment at the first interior vertex alone violates same-type maximality. -/
theorem actual_maximizer_no_left_duplicate [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2)
    (hU : (A∪corridorInterior p)∪B=univ) (hb : DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m)
    (z : A) (hz : z.val≠s) : ¬G.Adj z (p.getVert 1) := by
  classical
  intro hzedge
  let a : A := ⟨s,hs⟩
  let b : B := ⟨t,ht⟩
  let W := Fin (m+1)⊕B
  let U := (A∪corridorInterior p)∪B
  let H := corridorSupportGraph A B p
  let J := corridorSplit A B a b m
  let q : W := .inl 0
  let v : A⊕W := .inl z
  let w : A⊕W := .inr q
  obtain ⟨old,_,hold,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have sur : Function.Surjective (Subtype.val : U→V) := by
    intro i
    exact ⟨⟨i,by change i∈(A∪corridorInterior p)∪B;rw [hU];exact mem_univ _⟩,rfl⟩
  let f := (Equiv.sumAssoc A (Fin (m+1)) B).symm
  let e := (f.trans old).trans (Equiv.ofBijective (Subtype.val : U→V) ⟨Subtype.val_injective,sur⟩)
  have points (i) : e i=corridorLabel A B p m (f i) := hold (f i)
  let N := G.comap e
  let dN : DecidableRel N.Adj := Classical.decRel _
  let : DecidableRel N.Adj := dN
  let iso : N≃g G := SimpleGraph.Iso.comap e G
  have hg := iso.connected_iff.mpr hG
  let : Nontrivial (A⊕W) := e.nontrivial
  have hi (i j) : J.c i j≤(ofGraph N hg).c i j := by
    have hc := (first_bridge_rebracket _ _ _ _ _ _ _ i j).trans
      (corridor_joined_conductance A B p hs ht hAC hBC hmin m hD (f i) (f j))
    change J.c i j=if H.Adj (corridorLabel A B p m (f i)) (corridorLabel A B p m (f j)) then 1 else 0 at hc
    rw [←points,←points] at hc
    rw [hc]
    change (if H.Adj (e i) (e j) then (1:ℝ) else 0)≤(if N.Adj i j then 1 else 0)
    by_cases h : H.Adj (e i) (e j)
    · have h' : N.Adj i j := (corridorSupportGraph_le A B p) h
      simp [h,h']
    · simp only [ite_eq_right h];split <;> norm_num
  have za : z≠a := fun eq ↦ hz (congrArg Subtype.val eq)
  have zunit : 1≤(occupiedClique A a).c z a := by
    change 1≤(if z≠a then (1:ℝ) else 0);simp [za]
  have miss : J.c v w=0 := by
    change (if z=a ∧ q=q then (1:ℝ) else 0)=0
    simp [za]
  have ev : e v=z.val := points v
  have ew : e w=p.getVert 1 := points w
  have edge : N.Adj v w := by change G.Adj (e v) (e w);rwa [ev,ew]
  have bond : (ofGraph N hg).c v w=1 := by change (if N.Adj v w then (1:ℝ) else 0)=1;simp [edge]
  have hbound := add_unit_dominated_actual_pair J (ofGraph N hg) v w (by simp [v,w]) hi miss bond
  have vol := electrical_volume_graphIso N G hg hG iso
  have cc : (Fintype.card (A⊕W):ℝ)=(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_congr e
  have win := spanning_second_attachment_not_max (occupiedClique A a) (corridorRight B b m)
    a q z za zunit N hg hbound (by dsimp only; rw [cc,vol]; exact hb) (e.symm x)
  obtain ⟨T,dT,hT,eqT⟩ := simpleUnit_realization J (corridor_split_simple A B a b m)
  let : DecidableRel T.Adj := dT
  have upper := same_type_maximizer_bounds_equiv hG x hm T hT e.symm (e.symm x)
  rw [eqT] at upper
  have equality := randomTarget_graphIso N G hg hG iso (e.symm x) x
  exact (not_lt_of_ge upper) (equality ▸ win)

/-- Both attachment orientations are covered, using the literal reverse
walk in the right-hand case. No spanning graph edges other than the two
cliques and the chosen consecutive path edges remain. -/
theorem actual_maximizer_no_extra_attachment [DecidableRel G.Adj] (hG : G.Connected) (x : V)
    (hm : IsGlobalKemenyMaximizer G hG x)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (hU : (A∪corridorInterior p)∪B=univ)
    (hb : DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m)
    (hb' : DuplicateMargin hG B A ⟨t,ht⟩ ⟨s,hs⟩ m) : G=corridorSupportGraph A B p := by
  by_contra h
  have hall : (A∪B)∪corridorInterior p=univ := by simpa only [Finset.union_right_comm] using hU
  rcases actual_spanning_duplicate A B p hs ht hmin hD' hall h with ⟨z,hz,hne,he⟩|⟨z,hz,hne,he⟩
  · exact actual_maximizer_no_left_duplicate hG x hm A B p hs ht hAC hBC hmin m hD hU hb ⟨z,hz⟩ hne he
  · have hmin' (b) (h : b∈B) (a) (h' : a∈A) : p.reverse.length≤G.dist b a := by
      rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm]; exact hmin a h' b h
    have hU' : (B∪corridorInterior p.reverse)∪A=univ := by
      simpa only [corridor_interior_reverse,Finset.union_assoc,Finset.union_left_comm,Finset.union_comm] using hU
    exact actual_maximizer_no_left_duplicate hG x hm B A p.reverse ht hs hBC hAC hmin' m
      (by simpa only [SimpleGraph.Walk.length_reverse] using hD) hU' hb' ⟨z,hz⟩ hne
      (by simpa only [SimpleGraph.Walk.getVert_reverse] using he)

#print axioms add_unit_dominated_actual_pair
#print axioms actual_maximizer_no_left_duplicate
#print axioms actual_maximizer_no_extra_attachment
end
end KiwiLean.S0007
