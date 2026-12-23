import KiwiLean.S0007.CorridorMarginArithmetic

/-! No electrical or switching margin is assumed: actual clique sizes,
actual omitted vertex count, and the two genuine outsider-neighbor caps
supply both strict comparison tests. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical KiwiLean.S0001
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} {s t : V}

omit [Nontrivial V] in
lemma graph_volume_order_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    volume (ofGraph G hG)≤(Fintype.card V:ℝ)^2 := by
  change (∑i,degreeMass (ofGraph G hG) i)≤_
  simp_rw [graph_degreeMass]
  calc
    _ ≤ ∑_i : V,(Fintype.card V:ℝ) := Finset.sum_le_sum fun i _ ↦ by
      exact_mod_cast (G.degree_lt_card_verts i).le
    _ = _ := by simp [pow_two]

lemma graph_two_K_bound (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (x : V) :
    2*randomTarget (ofGraph G hG) x≤(Fintype.card V:ℝ)*volume (ofGraph G hG) := by
  let N := ofGraph G hG
  let d := degreeMass N
  have bound := weightSum_bounded (degreeMass_nonneg N) (degreeMass_nonneg N)
    (fun i j ↦ (resistance_lt_card G hG i j).le)
  rw [kemeny_eq_weighted_resistance]
  change 2*(weightSum d d (resistance N)/2/volume N)≤(Fintype.card V:ℝ)*volume N
  rw [show 2*(weightSum d d (resistance N)/2/volume N)=weightSum d d (resistance N)/volume N by ring]
  exact (div_le_iff₀ (volume_pos N)).mpr bound

omit [Fintype V] [Nontrivial V] in
lemma occupied_clique_volume (A : Finset V) (a : A) :
    volume (occupiedClique A a)=(A.card:ℝ)*(A.card-1:ℝ) := by
  let : Nonempty A := ⟨a⟩
  have ap : 1≤A.card := Finset.card_pos.mpr ⟨a,a.property⟩
  change volume (completeNetwork A)=_
  unfold volume weightMass completeNetwork
  simp_rw [graph_degreeMass,SimpleGraph.complete_graph_degree]
  simp [Nat.cast_sub ap]
  ring

private lemma split_masses {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Network X) (B : Network Y) (a : X) (b : Y) :
    let J := unitJoin A B a b
    let L := leftVertices X Y
    massOn (degreeMass J) L=volume A+1 ∧ massOn (degreeMass J) Lᶜ=volume B+1 := by
  classical
  constructor <;> unfold massOn weightMass onSet <;> rw [Fintype.sum_sum_type] <;>
    simp [leftVertices,join_unit_degree_left,join_unit_degree_right,Finset.sum_add_distrib,
      Cut.cutDelta,volume,weightMass]

private lemma large_side_volume (n a : ℝ) (hn : 20≤n) (ha : n/4≤a) : n^2/20≤a*(a-1) := by
  have H := mul_le_mul ha (show n/5≤a-1 by linarith) (show 0≤n/5 by linarith) (show 0≤a by linarith)
  nlinarith only [H]

/-- Every margin in the two final switches follows from actual graph
data. t is sqrt n (it may equivalently be supplied as q^2 with q^4=n).
One-quarter sizes suffice; .332n is more than required. -/
theorem actual_corridor_switch_margins [DecidableRel G.Adj] (hG : G.Connected)
    (A B : Finset V) (p : G.Walk s t) (hs : s∈A) (ht : t∈B)
    (hAC : G.IsClique (A : Set V)) (hBC : G.IsClique (B : Set V))
    (hmin : ∀ a∈A,∀ b∈B,p.length≤G.dist a b) (m : ℕ) (hD : p.length=m+2) (hD' : 3≤p.length)
    (T : ℝ) (hT : 0≤T) (hTs : T^2=(Fintype.card V:ℝ)) (hn : 10^40≤Fintype.card V)
    (hsA : (Fintype.card V:ℝ)/4≤A.card) (hsB : (Fintype.card V:ℝ)/4≤B.card)
    (hO : (((A∪corridorInterior p)∪B)ᶜ.card:ℝ)≤4260*T)
    (hA : ∀ z∉A,(A.filter (G.Adj z)).card<⌈2*T⌉₊)
    (hB : ∀ z∉B,(B.filter (G.Adj z)).card<⌈2*T⌉₊) :
    let r := ((A∪corridorInterior p)∪B)ᶜ.card
    (0<r → InsertionMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m r) ∧
    (r=0 → DuplicateMargin hG A B ⟨s,hs⟩ ⟨t,ht⟩ m) := by
  classical
  let n : ℝ := Fintype.card V
  let a : A := ⟨s,hs⟩
  let b : B := ⟨t,ht⟩
  let W := Fin (m+1)⊕B
  let J := corridorSplit A B a b m
  let L := leftVertices A W
  let M := volume (ofGraph G hG)
  let r := ((A∪corridorInterior p)∪B)ᶜ.card
  let u := ⌈2*T⌉₊
  let : Nontrivial (A⊕W) := ⟨⟨.inl a,.inr (.inr b),by simp⟩⟩
  have hnR : (10:ℝ)^40≤n := by dsimp only [n];exact_mod_cast hn
  have npos : 0<n := by linarith only [hnR]
  have Tlarge : 1≤T := by
    by_contra! h
    have H := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤1+T by positivity)
    change T^2=n at hTs
    nlinarith only [H,hTs,hnR]
  have ucap : (u:ℝ)≤3*T := by
    have H := Nat.ceil_lt_add_one (a:=2*T) (by positivity)
    change (↑⌈2*T⌉₊:ℝ)≤3*T
    linarith only [H,Tlarge]
  have rn : (r:ℝ)≤n := by dsimp only [r,n];exact_mod_cast Finset.card_le_univ ((A∪corridorInterior p)∪B)ᶜ
  have oldcc : (Fintype.card (A⊕W):ℝ)≤n := by
    obtain ⟨e,_,_,_,_⟩ := corridor_label_bijections A B p hs ht hmin m hD
    have h := Fintype.card_congr (((Equiv.sumAssoc A (Fin (m+1)) B).symm).trans e)
    rw [Fintype.card_coe] at h
    dsimp only [W,n]
    exact_mod_cast h.trans_le (Finset.card_le_univ _)
  have oldpos := volume_pos J
  obtain ⟨H,dH,hH,he⟩ := simpleUnit_realization J (corridor_split_simple A B a b m)
  let : DecidableRel H.Adj := dH
  have vJ := graph_volume_order_bound H hH
  have kJ := graph_two_K_bound H hH (.inl a)
  rw [he] at vJ kJ
  have vj : volume J≤n^2 := vJ.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) oldcc 2)
  have kj : 2*randomTarget J (.inl a)≤n^3 := by
    have h := mul_le_mul oldcc vj oldpos.le npos.le
    nlinarith only [h,kJ]
  have sides := split_masses (occupiedClique A a) (corridorRight B b m) a (.inl 0)
  have leA := large_side_volume n A.card (by linarith only [hnR]) hsA
  have leB := large_side_volume n B.card (by linarith only [hnR]) hsB
  have wA : n^2/20≤massOn (degreeMass J) L := by
    rw [sides.1,occupied_clique_volume];linarith only [leA]
  have wB : n^2/20≤massOn (degreeMass J) Lᶜ := by
    have pos : 0≤volume (corridorMiddle m) := by rw [show volume (corridorMiddle m)=2*(m:ℝ) from path_volume m];positivity
    rw [sides.2,corridorRight,join_unit_volume,occupied_clique_volume];linarith only [leB,pos]
  have vol := electrical_volume_equiv_conductance J (corridorJoined A B a b m)
    (Equiv.sumAssoc A (Fin (m+1)) B).symm (first_bridge_rebracket _ _ _ _ _ _ _)
  have degree := actual_electrical_volume_budget hG A B p hs ht hAC hBC hmin m hD hD'
    u (fun z hz ↦ (hA z hz).le) (fun z hz ↦ (hB z hz).le)
  have degrees : M-volume J≤((r*(r-1)+2*(r*(2*u+3))+4*u:ℕ):ℝ) := by
    have eq : (A∪B)∪corridorInterior p=(A∪corridorInterior p)∪B := Finset.union_right_comm _ _ _
    dsimp only [r,M]; rw [vol];simpa only [eq] using degree
  have rd : ((r-1:ℕ):ℝ)≤r := by exact_mod_cast Nat.sub_le r 1
  push_cast at degrees
  have dg : M-volume J≤(r:ℝ)^2+2*r*(2*u+3)+4*u := by
    nlinarith only [degrees,mul_le_mul_of_nonneg_left rd (Nat.cast_nonneg r)]
  have out := corridor_margin_arithmetic n T r u M (volume J) (randomTarget J (.inl a))
    (massOn (degreeMass J) L) (massOn (degreeMass J) Lᶜ) hnR hT hTs (Nat.cast_nonneg r) hO rn ucap
    (volume_pos _) (graph_volume_order_bound G hG) oldpos.le vj kj wA wB dg
  exact ⟨fun h ↦ out.1 (by exact_mod_cast h),fun h ↦ out.2 (by exact_mod_cast h)⟩

#print axioms graph_two_K_bound
#print axioms actual_corridor_switch_margins
end
end KiwiLean.S0007
