# S0007 global graph: two actual heavy cells and shortest corridor (unchecked)

Draft connects the two canonical clusters from the real graph to actual shortest endpoints, the discarded mass bound, layer bridge resistance and the finite omitted-vertex estimate. Pending proof checking; no global Kemeny badge.

````lean
import KiwiLean.S0007.ProjectObjective
import KiwiLean.S0007.ClusterStats
import KiwiLean.S0007.LayerBridges
import KiwiLean.S0007.CorridorActualPartition

/-! Between best-cut stability and local edge forcing: recover a genuine
shortest path between the two heavy cells, rather than a quotient-tree
path. The weight projection below only demands the two-cell distance
estimate on supported pairs; every discarded endpoint is charged at the
trivial ambient-diameter rate. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem weighted_two_support (w l : V→ℝ) (A : Finset V) (R : V→V→ℝ)
    (D ε n : ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (hε : 0≤ε) (hn : 0≤n) (hr : ∀ i j,R i j≤n)
    (hd : ∀ i j,w i≠0 → w j≠0 → R i j≤D*crossIndicator A i j+ε)
    (hM : 0<weightMass (w+l)) :
    weightedK (w+l) R ≤
      D*(massOn w A*massOn w Aᶜ/weightMass (w+l))+
        ε*weightMass (w+l)/2+n*weightMass l := by
  classical
  let K (i j : V) := if w i=0 ∨ w j=0 then n else D*crossIndicator A i j
  have Kbd (i j : V) : R i j-K i j≤ε := by
    by_cases h : w i=0 ∨ w j=0
    · simp only [K,ite_eq_left h]; linarith only [hr i j,hε]
    · simp only [K,ite_eq_right h]
      linarith only [hd i j (fun h' ↦ h (Or.inl h')) (fun h' ↦ h (Or.inr h'))]
  have z (i j : V) : w i*w j*K i j = D*(w i*w j*crossIndicator A i j) := by
    by_cases hi : w i=0
    · simp [hi]
    by_cases hj : w j=0
    · simp [hj]
    simp [K,hi,hj]; ring
  have Ksum : weightedNumerator (pushWeight id w) K=D*massOn w A*massOn w Aᶜ := by
    rw [pushWeight_numerator]
    change (∑i,∑j,w i*w j*K i j)/2=_
    simp_rw [z,←Finset.mul_sum]
    change D*weightSum w w (crossIndicator A)/2=_
    rw [cross_weight_sum];ring
  have base := projected_weighted_bound w l hw hl id K R ε n hε hn Kbd hr hM
  rw [Ksum] at base
  calc _ ≤ _ := base
       _ = _ := by ring

/-- All conclusions use the same path and complementary omission set. No path,
geodesic witness, resistance bound, or coverage certificate is an input. -/
theorem two_actual_core_geodesic (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (A B : Finset V) (hA : A.Nonempty) (hB : B.Nonempty)
    (hAB : Disjoint A B) (a₀ b₀ : ℝ) (ha₀ : 0≤a₀) (hb₀ : 0≤b₀)
    (diamA : ∀ u∈A,∀ v∈A,(G.dist u v:ℝ)≤a₀)
    (diamB : ∀ u∈B,∀ v∈B,(G.dist u v:ℝ)≤b₀)
    (w l : V→ℝ) (hw : ∀ i,0≤w i) (hl : ∀ i,0≤l i)
    (he : w+l=degreeMass (ofGraph G hc)) (hsupp : ∀ i,w i≠0 → i∈A ∨ i∈B) (x : V) :
    ∃ a∈A,∃ b∈B,∃ p : G.Walk a b,
      let D := p.length
      let E := ((A∪B)∪corridorInterior p)ᶜ
      let M := volume (ofGraph G hc)
      D=G.dist a b ∧ (∀ i∈A,∀ j∈B,D≤G.dist i j) ∧
      E.card+A.card+B.card+(D-1)=Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        (D:ℝ)*(massOn w A*massOn w B/M)+(a₀+b₀)*M/2+(Fintype.card V:ℝ)*weightMass l ∧
      ∀ i∈A,∀ j∈B,((D-2-2*E.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j := by
  classical
  have hn : (A ×ˢ B).Nonempty := hA.product hB
  obtain ⟨z,hz,hmin⟩ := Finset.exists_min_image (A ×ˢ B) (fun z : V×V ↦ G.dist z.1 z.2) hn
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
  obtain ⟨p,_,hp⟩ := hc.exists_path_of_dist z.1 z.2
  have shortest (i) (hi : i∈A) (j) (hj : j∈B) : p.length≤G.dist i j := by
    rw [hp]; exact hmin (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)
  have pd : 0<p.length := by
    rw [hp]; apply Nat.pos_of_ne_zero
    intro heq
    have same := hc.dist_eq_zero_iff.mp heq
    exact (Finset.disjoint_left.mp hAB ha) (same.symm ▸ hb)
  let N := ofGraph G hc
  let M := volume N
  let E := ((A∪B)∪corridorInterior p)ᶜ
  have cross (u) (hu : u∈A) (v) (hv : v∈B) :
      (G.dist u v:ℝ)≤(p.length:ℝ)+a₀+b₀ := by
    have tr₁ : (G.dist u v:ℝ)≤G.dist u z.1+(G.dist z.1 v:ℝ) :=
      by exact_mod_cast hc.dist_triangle (u:=u) (v:=z.1) (w:=v)
    have tr₂ : (G.dist z.1 v:ℝ)≤G.dist z.1 z.2+(G.dist z.2 v:ℝ) :=
      by exact_mod_cast hc.dist_triangle (u:=z.1) (v:=z.2) (w:=v)
    rw [hp]; linarith only [tr₁,tr₂,diamA _ hu _ ha,diamB _ hb _ hv]
  have bound (u v) (hu : w u≠0) (hv : w v≠0) :
      resistance N u v≤(p.length:ℝ)*crossIndicator A u v+(a₀+b₀) := by
    apply (resistance_le_graph_distance G hc u v).trans
    rcases hsupp u hu with hua|hub <;> rcases hsupp v hv with hva|hvb
    · simp [crossIndicator,hua,hva]; linarith only [diamA _ hua _ hva,hb₀]
    · have hnot : v∉A := fun ha' ↦ Finset.disjoint_left.mp hAB ha' hvb
      simp [crossIndicator,hua,hnot]; linarith only [cross u hua v hvb]
    · have hnot : u∉A := fun ha' ↦ Finset.disjoint_left.mp hAB ha' hub
      rw [SimpleGraph.dist_comm (G:=G) (u:=u) (v:=v)]; simp [crossIndicator,hnot,hva]; linarith only [cross v hva u hub]
    · have un : u∉A := fun hu' ↦ Finset.disjoint_left.mp hAB hu' hub
      have vn : v∉A := fun hv' ↦ Finset.disjoint_left.mp hAB hv' hvb
      simp [crossIndicator,un,vn]; linarith only [diamB _ hub _ hvb,ha₀]
  have side : massOn w Aᶜ=massOn w B := by
    apply congrArg weightMass
    funext v
    by_cases h : w v=0
    · simp [onSet,h]
    rcases hsupp v h with hv|hv
    · have hn := Finset.disjoint_left.mp hAB hv
      simp [onSet,hv,hn]
    · have hn : v∉A := fun h' ↦ Finset.disjoint_left.mp hAB h' hv
      simp [onSet,hv,hn]
  have hbnd := weighted_two_support w l A (resistance N) p.length (a₀+b₀) (Fintype.card V)
    hw hl (add_nonneg ha₀ hb₀) (Nat.cast_nonneg _) (fun i j ↦ (resistance_lt_card G hc i j).le)
    bound (by rw [he]; exact volume_pos N)
  have count := (actual_corridor_partition A B p ha hb shortest pd).2.2.2
  refine ⟨z.1,ha,z.2,hb,p,hp,shortest,count,?_,?_⟩
  · rw [he,side] at hbnd
    rw [kemeny_eq_weighted_resistance]; exact hbnd
  · intro i hi j hj
    apply resistance_of_shortest_cluster_corridor G hc A B E z.1 z.2 i j p ha hb hi hj shortest
    intro v
    by_cases h₁ : v∈A
    · exact Or.inl h₁
    by_cases h₂ : v∈B
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : v∈E
    · exact Or.inr (Or.inr (Or.inl h₃))
    have hI : v∈corridorInterior p := by simpa [E,h₁,h₂] using h₃
    obtain ⟨k,_,hk,hv⟩ := (mem_corridorInterior p v).mp hI
    exact Or.inr (Or.inr (Or.inr ⟨k,hk.le,hv⟩))

/-- Concrete specialization using the SAME degree clusters and weights as
actual_tree_cut_witness. Only degree mass outside the two selected cells
is lost: light mass is ≤nh and the other heavy cells give exactly
sum(W)-Wα-Wβ. Diameters are automatic, not input certificates. -/
theorem two_heavy_cells_geodesic (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (h : ℕ) (hh : 0<h)
    (α β : (heavyGraph G h).ConnectedComponent) (hne : α≠β) (x : V) :
    let A := clusterFiber G h α
    let B := clusterFiber G h β
    let f := clusterMap G h
    let w₀ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w₀
    let M := volume (ofGraph G hc)
    let n : ℝ := Fintype.card V
    let H : ℝ := h
    ∃ a∈A,∃ b∈B,∃ p : G.Walk a b,
      let D := p.length
      let E := ((A∪B)∪corridorInterior p)ᶜ
      D=G.dist a b ∧ (∀ i∈A,∀ j∈B,D≤G.dist i j) ∧
      E.card+A.card+B.card+(D-1)=Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        (D:ℝ)*(W α*W β/M)+
        (6*(activeSize G h α:ℝ)/H+6*(activeSize G h β:ℝ)/H)*M/2+
        n*(n*H+(weightMass W-W α-W β)) ∧
      ∀ i∈A,∀ j∈B,((D-2-2*E.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  let f : V→Q := clusterMap G h
  let d := degreeMass (ofGraph G hc)
  let d₀ (i : V) := if h≤G.degree i then (G.degree i:ℝ) else 0
  let d₁ (i : V) := if h≤G.degree i then (0:ℝ) else G.degree i
  let W := pushWeight f d₀
  let w (i : V) := if f i=α ∨ f i=β then d₀ i else 0
  let l (i : V) := d i-w i
  let n : ℝ := Fintype.card V
  have npos : 0≤n := Nat.cast_nonneg _
  have Hpos : 0<(h:ℝ) := by exact_mod_cast hh
  have fd (i : V) : d i=(G.degree i:ℝ) := by
    change (∑j,if G.Adj i j then (1:ℝ) else 0)=_
    rw [← G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]; simp
  have decom (i : V) : d i=d₀ i+d₁ i := by
    rw [fd]; by_cases z : h≤G.degree i <;> simp [d₀,d₁,z]
  have dp (i : V) : 0≤d i := degreeMass_nonneg _ _
  have wp (i : V) : 0≤w i := by dsimp [w,d₀]; split_ifs <;> positivity
  have lp (i : V) : 0≤l i := by
    dsimp [l,w,d₀]; rw [fd];split_ifs <;> simp
  have main : w+l=d := by funext i; change w i+(d i-w i)=d i; ring
  have mkA (i : V) : i∈A ↔ f i=α := mem_clusterFiber G h
  have mkB (i : V) : i∈B ↔ f i=β := mem_clusterFiber G h
  have active (i : V) (hhw : w i≠0) : i∈A ∨ i∈B := by
    by_contra! h'
    have h₁ : f i≠α := fun he ↦ h'.1 ((mkA i).mpr he)
    have h₂ : f i≠β := fun he ↦ h'.2 ((mkB i).mpr he)
    exact hhw (by simp [w,h₁,h₂])
  have nonempty (q : Q) : (clusterFiber G h q).Nonempty := by
    obtain ⟨v,hv⟩ := q.exists_rep
    exact ⟨v,(mem_clusterFiber G h).2 hv⟩
  have dis : Disjoint A B := Finset.disjoint_left.mpr fun i hi hi' ↦
    hne (((mkA i).mp hi).symm.trans ((mkB i).mp hi'))
  have ma : massOn w A=W α := by
    unfold massOn weightMass onSet W pushWeight
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : f i=α <;> simp [mkA,w,h']
  have mb : massOn w B=W β := by
    unfold massOn weightMass onSet W pushWeight
    apply Finset.sum_congr rfl
    intro i _
    by_cases h' : f i=β <;> simp [mkB,w,h']
  have split : onSet w A+onSet w B=w := by
    funext i
    by_cases ha : f i=α
    · have hb : f i≠β := ha ▸ hne
      simp [onSet,mkA,mkB,ha,hb]
    by_cases hb : f i=β
    · simp [onSet,mkA,mkB,ha,hb]
    simp [onSet,mkA,mkB,ha,hb,w]
  have wsum : weightMass w=W α+W β := by
    calc _ = weightMass (onSet w A)+weightMass (onSet w B) := by rw [←weightMass_add,split]
         _ = _ := congrArg₂ (·+·) ma mb
  have cap (i : V) : d₁ i≤h := by
    by_cases e : h≤G.degree i
    · simp [d₁,e]
    · have lo : G.degree i≤h := by omega
      dsimp [d₁];rw [ite_eq_right e];exact_mod_cast lo
  have light : weightMass d₁≤n*h := by
    simpa [weightMass,n,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ cap i)
  have oldsum : weightMass d=weightMass d₀+weightMass d₁ := by
    rw [←weightMass_add]; exact congrArg weightMass (funext decom)
  have ls : weightMass l≤n*h+(weightMass W-W α-W β) := by
    have old := weightMass_add w l
    rw [main,wsum,oldsum] at old
    have wt : weightMass W=weightMass d₀ := pushWeight_total f d₀
    linarith only [old,wt,light]
  have diam (q : Q) (i) (hi : i∈clusterFiber G h q) (j) (hj : j∈clusterFiber G h q) :
      (G.dist i j:ℝ)≤6*(activeSize G h q:ℝ)/h := by
    have hi' := (mem_clusterFiber G h).mp hi
    have hj' := (mem_clusterFiber G h).mp hj
    have ds := fiber_diameter_allowance G h hh i j (hi'.trans hj'.symm)
    rw [hi'] at ds
    apply (le_div_iff₀ Hpos).mpr
    exact_mod_cast (Nat.le_div_iff_mul_le hh).mp ds
  obtain ⟨a,ha,b,hb,p,hp,hmin,hcount,hu,hr⟩ := two_actual_core_geodesic G hc A B
    (nonempty α) (nonempty β) dis _ _ (by positivity) (by positivity) (diam α) (diam β)
    w l wp lp main active x
  refine ⟨a,ha,b,hb,p,hp,hmin,hcount,?_,hr⟩
  rw [ma,mb] at hu
  exact hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left ls npos) _)

/-- Scalar specialization of the preceding *actual* partition and distance
estimate. No separate supplied lower bound on D, or upper bound on omitted
vertices, is used. cap is the winning cut cross mass and m is the discarded
heavy mass, bounded by the square of the discarded active size X. -/
theorem long_corridor_few_omissions {q n H s k t K M cap A B X D O m : ℝ}
    (hq : 10^10≤q) (hn : n=q^4) (hH : q^2≤H) (hH' : H≤q^2+1)
    (hs : 0≤s) (hsn : s≤n) (hk : 0≤k) (ht : t+1=n-s+k)
    (hsnear : |s-2*n/3|≤13*q^3)
    (hB : n^2/20≤s^2/8) (hma : 0≤M) (hmM : M≤n^2)
    (hA : 0≤A) (hB' : 0≤B) (hX : 0≤X) (hX' : X≤530*q^2)
    (hsize : A+B+X=s) (hrm : m≤X^2) (hcap : cap≤s^2/8)
    (hD : 1≤D) (hc : O+A+B+(D-1)=n)
    (htB : t*(s^2/8)≤n^3/54+q^10/8)
    (hlower : n^3/54-n^2/3≤K)
    (hupper : K≤D*cap+(6*A/H+6*B/H)*M/2+n*(n*H+m)) :
    t-D≤123*q^2 ∧ O≤655*q^2 ∧ (332/1000:ℝ)*n≤D := by
  have qpos : 0<q := by linarith
  have npos : 0<n := by rw [hn]; positivity
  have hp : 0<H := (sq_pos_of_pos qpos).trans_le hH
  have one : 1≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have huge : 280901≤q^2 := by nlinarith only [sq_nonneg (q-1),hq]
  have ab : A+B≤n := by linarith only [hsize,hX,hsn]
  have am : (A+B)*M≤n*n^2 := mul_le_mul ab hmM hma npos.le
  have scale : q^12≤q^10*H := by
    have := mul_le_mul_of_nonneg_left hH (show 0≤q^10 by positivity)
    nlinarith only [this]
  have diam : (6*A/H+6*B/H)*M/2≤3*q^10 := by
    rw [show (6*A/H+6*B/H)*M/2=3*((A+B)*M)/H by ring]
    apply (div_le_iff₀ hp).mpr
    rw [hn] at am
    nlinarith only [am,scale]
  have lgt : n*(n*H)≤q^10+q^8 := by
    have := mul_le_mul_of_nonneg_left hH' (sq_nonneg n)
    rw [hn] at this ⊢
    nlinarith only [this]
  have rem : n*m≤280900*q^8 := by
    have sq := pow_le_pow_left₀ hX hX' 2
    have aux := mul_le_mul_of_nonneg_left (hrm.trans sq) npos.le
    rw [hn] at aux ⊢
    nlinarith only [aux]
  have small : 280901*q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right huge (show 0≤q^8 by positivity)
    nlinarith only [this]
  have small' : q^8≤q^10 := by
    have := mul_le_mul_of_nonneg_right one (show 0≤q^8 by positivity)
    nlinarith only [this]
  have err : (6*A/H+6*B/H)*M/2+n*(n*H+m)≤5*q^10 := by
    nlinarith only [diam,lgt,rem,small]
  have kbd : K≤D*(s^2/8)+5*q^10 := by
    have := mul_le_mul_of_nonneg_left hcap (show 0≤D by linarith)
    linarith only [this,hupper,err]
  have lower_d : (t-D)*(s^2/8) ≤ q^10/8+q^10/3+5*q^10 := by
    have cz : n^2≤q^10 := by rw [hn]; nlinarith only [small']
    nlinarith only [htB,hlower,kbd,cz]
  have posB : 0<s^2/8 := lt_of_lt_of_le (by positivity) hB
  have gap : t-D≤123*q^2 := by
    by_contra! hgap
    have lhs := mul_lt_mul_of_pos_right hgap posB
    have rhs := mul_le_mul_of_nonneg_left hB (show 0≤123*q^2 by positivity)
    rw [hn] at rhs
    nlinarith only [lower_d,lhs,rhs,show 0<q^10 by positivity]
  have omit : O≤655*q^2 := by linarith only [gap,ht,hc,hsize,hX',hk,one]
  have q23 : q^2≤q^3 := by
    have := mul_le_mul_of_nonneg_right (show 1≤q by linarith) (sq_nonneg q)
    nlinarith only [this]
  have nsmall : 137*q^3≤n/1000 := by
    have := mul_le_mul_of_nonneg_right (show 137000≤q by linarith) (show 0≤q^3 by positivity)
    rw [hn]; nlinarith only [this]
  refine ⟨gap,omit,?_⟩
  have hs' := (abs_le.mp hsnear).2
  linarith only [hs',gap,ht,hk,one,q23,nsmall,npos]

#print axioms two_actual_core_geodesic
#print axioms two_heavy_cells_geodesic
#print axioms long_corridor_few_omissions
end
end KiwiLean.S0007

````
