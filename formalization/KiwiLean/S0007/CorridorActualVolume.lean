import KiwiLean.S0007.CorridorActualIsometry

/-! The volume in the switching certificate is the actual graph degree
volume, including the omitted vertices. The old graph on all V can be
disconnected, so we never construct a random walk on its isolated vertices. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {s t : V}

private lemma sum_on_actual_support (U : Finset V) (f : V→ℝ) (h : ∀ x∉U,f x=0) :
    ∑x,f x=∑x:U,f x := by
  classical
  let E := Equiv.sumCompl (fun x : V ↦ x∈U)
  have he := E.sum_comp f
  rw [Fintype.sum_sum_type] at he
  change (∑x:U,f x)+(∑x:{v : V//v∉U},f x)=∑x,f x at he
  have hz : (∑x:{v : V//v∉U},f x)=0 := sum_eq_zero fun x _ ↦ h x x.property
  rw [hz,add_zero] at he
  exact he.symm

omit [DecidableEq V] in
private lemma indicator_sum_eq_degree (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    (∑y,if H.Adj x y then (1:ℝ) else 0)=(H.degree x:ℝ) := by
  rw [←H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter]
  simp

omit [Fintype V] in
private lemma supported_edge {A B : Finset V} (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    {x y : V} (he : (corridorSupportGraph A B p).Adj x y) :
    x∈(A∪corridorInterior p)∪B ∧ y∈(A∪corridorInterior p)∪B := by
  have pt (j) (hj : j≤p.length) : p.getVert j∈(A∪corridorInterior p)∪B := by
    by_cases h : j=0
    · subst j;rw [SimpleGraph.Walk.getVert_zero];exact mem_union_left _ (mem_union_left _ hs)
    by_cases h' : j=p.length
    · rw [h',SimpleGraph.Walk.getVert_length];exact mem_union_right _ ht
    exact mem_union_left _ (mem_union_right _ ((mem_corridorInterior p _).mpr ⟨j,by omega,by omega,rfl⟩))
  rcases he.2 with h|h|⟨j,hj,h|h⟩
  · exact ⟨mem_union_left _ (mem_union_left _ h.1),mem_union_left _ (mem_union_left _ h.2)⟩
  · exact ⟨mem_union_right _ h.1,mem_union_right _ h.2⟩
  · exact ⟨h.1.symm ▸ pt j hj.le,h.2.symm ▸ pt (j+1) (by omega)⟩
  · exact ⟨h.2.symm ▸ pt (j+1) (by omega),h.1.symm ▸ pt j hj.le⟩

/-- The nonspanning core is measured only on its connected old vertices;
its volume nevertheless equals the total degree sum counting isolated
omissions as zero. -/
theorem actual_core_degree_volume (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) :
    volume (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m)=∑x,((corridorSupportGraph A B p).degree x:ℝ) := by
  classical
  let H := corridorSupportGraph A B p
  let U := (A∪corridorInterior p)∪B
  let J := corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m
  let R (x y : V) : ℝ := if H.Adj x y then 1 else 0
  have vanishR (x y) (hy : y∉U) : R x y=0 := ite_eq_right (fun h ↦ hy (supported_edge p hs ht h).2)
  have vanishL (x y) (hx : x∉U) : R x y=0 := ite_eq_right (fun h ↦ hx (supported_edge p hs ht h).1)
  have row (x : V) : (H.degree x:ℝ)=∑y:U,R x y :=
    (indicator_sum_eq_degree H x).symm.trans (sum_on_actual_support U (R x) (vanishR x))
  have zdeg (x) (hx : x∉U) : (H.degree x:ℝ)=0 := by
    rw [row];exact sum_eq_zero fun y _ ↦ vanishL x y hx
  obtain ⟨e,_,he,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
  have hc (i j) : J.c i j=R (e i) (e j) := by
    change J.c i j=if H.Adj (e i) (e j) then 1 else 0
    rw [he,he];exact corridor_joined_conductance A B p hs ht hsC htC hmin m hD i j
  change (∑i,∑j,J.c i j)=∑x,(H.degree x:ℝ)
  simp_rw [hc]
  calc
    _ = ∑i,∑j:U,R (e i) j := sum_congr rfl fun i _ ↦ e.sum_comp (fun j : U ↦ R (e i) j)
    _ = ∑i:U,∑j:U,R i j := e.sum_comp (fun i : U ↦ ∑j:U,R i j)
    _ = ∑i:U,(H.degree i:ℝ) := sum_congr rfl fun i _ ↦ (row i).symm
    _ = _ := (sum_on_actual_support U (fun x ↦ (H.degree x:ℝ)) zdeg).symm

/-- The missing-degree budget in the literal electrical normalization
used by both the omitted-vertex insertion and duplicate-attachment tests. -/
theorem actual_electrical_volume_budget [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hsC : G.IsClique (A : Set V)) (htC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (u : ℕ) (hA : ∀ z∉A,(A.filter (G.Adj z)).card≤u) (hB : ∀ z∉B,(B.filter (G.Adj z)).card≤u) :
    let r := ((A∪B)∪corridorInterior p)ᶜ.card
    volume (ofGraph G hG)-volume (corridorJoined A B ⟨s,hs⟩ ⟨t,ht⟩ m) ≤
      ((r*(r-1)+2*(r*(2*u+3))+4*u:ℕ):ℝ) := by
  let H := corridorSupportGraph A B p
  let r := ((A∪B)∪corridorInterior p)ᶜ.card
  have h := actual_corridor_degree_budget A B p hs ht hmin hD' u hA hB
  change (∑x,G.degree x)≤(∑x,H.degree x)+r*(r-1)+2*(r*(2*u+3))+4*u at h
  have hg : volume (ofGraph G hG)=∑x,(G.degree x:ℝ) :=
    sum_congr rfl fun x _ ↦ indicator_sum_eq_degree G x
  have hh := actual_core_degree_volume A B p hs ht hsC htC hmin m hD
  rw [hg,hh]
  apply sub_le_iff_le_add.mpr
  have ar : (∑x,G.degree x)≤r*(r-1)+2*(r*(2*u+3))+4*u+∑x,H.degree x := by omega
  exact_mod_cast ar

#print axioms actual_core_degree_volume
#print axioms actual_electrical_volume_budget
end KiwiLean.S0007
