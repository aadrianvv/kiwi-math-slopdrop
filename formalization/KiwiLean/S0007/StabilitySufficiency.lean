import KiwiLean.S0007.StabilityConditions
import KiwiLean.S0007.LayerBridges
import KiwiLean.S0007.CorridorActualPartition
import KiwiLean.S0007.ShapeComparisons
import KiwiLean.S0007.HeavyObjective
import Mathlib.Analysis.Real.Sqrt

/-! A finite Kemeny lower bound on every actual shortest near-clique
corridor. Its inputs are just the two sets and their minimum distance.
No resistance, degree-mass, attachment or omission certificate is input. -/
namespace KiwiLean.S0007
open Finset Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma cell_mass_plus_loss (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    C.card^2 ≤ (∑ x∈C,G.degree x)+lostSlots G C := by
  have loss : lostSlots G C = ∑ x∈C,(C.filter (fun y=>¬G.Adj x y)).card := by
    unfold lostSlots
    apply sum_congr rfl
    intro x _
    apply congrArg Finset.card
    ext y
    simp only [mem_filter]
  rw [loss]
  have row (x : V) : C.card ≤ G.degree x+(C.filter (fun y=>¬G.Adj x y)).card := by
    have H := C.card_filter_add_card_filter_not (G.Adj x)
    have bound : (C.filter (G.Adj x)).card ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree]
      apply card_le_card
      intro y hy
      exact (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2
    omega
  have total := sum_le_sum (s := C) (fun x _ => row x)
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,pow_two,sum_add_distrib] using total

omit [DecidableEq V] in
private theorem degree_indicator_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter,Finset.card_filter]

private theorem degreeMass_simple_graph (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    degreeMass (ofGraph G hc) x=(G.degree x:ℝ) := by
  change (∑ y, if G.Adj x y then (1:ℝ) else 0)=_
  rw [←G.card_neighborFinset_eq_degree,G.neighborFinset_eq_filter]
  simp

private theorem massOn_finite_set (d : V → ℝ) (C : Finset V) : massOn d C=∑ x∈C,d x := by
  classical simp [massOn,weightMass,onSet]

/-- The sum of *all* degrees on a geodesic's internal vertices is ≤3n,
because each graph vertex sees at most three indices on that geodesic. -/
theorem interior_degree_le_three_order (G : SimpleGraph V) [DecidableRel G.Adj] {s t : V} (p : G.Walk s t)
    (hp : p.length=G.dist s t) : (∑ x∈corridorInterior p,G.degree x) ≤ 3*Fintype.card V := by
  classical
  let I := corridorInterior p
  have near (z : V) : (I.filter (G.Adj z)).card ≤ 3 := by
    let f := fun i : Fin (p.length+1) => p.getVert i
    let L := univ.filter (fun i : Fin (p.length+1) => G.Adj z (p.getVert i))
    have sub : I.filter (G.Adj z) ⊆ L.image f := by
      intro x hx
      obtain ⟨hxi,hzx⟩ := mem_filter.mp hx
      obtain ⟨i,_,hi,he⟩ := (mem_corridorInterior p x).mp hxi
      let j : Fin (p.length+1) := ⟨i,by omega⟩
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,he ▸ hzx⟩,he.symm⟩
    exact (card_le_card sub).trans (Finset.card_image_le.trans (shortest_neighborhood_card p hp z))
  calc (∑ x∈I,G.degree x) = ∑ z,∑ x∈I,if G.Adj x z then 1 else 0 := by simp_rw [degree_indicator_of_adj]; rw [sum_comm]
       _ = ∑ z,(I.filter (G.Adj z)).card := by
         apply sum_congr rfl; intro z _; rw [card_filter]
         apply sum_congr rfl; intro x _; simp only [G.adj_comm x z]
       _ ≤ ∑ _z : V, (3:ℕ) := sum_le_sum (fun z _ => near z)
       _ = 3*Fintype.card V := by simp [Nat.mul_comm]

def corridorSpare (n a b D : ℝ) : ℝ := n+1-a-b-D

def effectiveBridges (n a b D : ℝ) : ℝ := max 0 (D-2-2*corridorSpare n a b D)

def stableSideMass (a b lossA lossB : ℝ) : ℝ := max 0 (min (a^2-lossA) (b^2-lossB))

private theorem cross_share_lower {x y M l loss : ℝ} (hx : 0≤x) (hy : 0≤y) (hm : 0<M)
    (hl : 0≤l) (hlx : l≤x) (hly : l≤y) (nonneg : x+y≤M) (rest : M≤x+y+loss) :
    (l-loss)/2 ≤ x*y/M := by
  apply (le_div_iff₀ hm).mpr
  have hLoss : 0 ≤ loss := by linarith
  have hxM : l ≤ M := by linarith
  have p := mul_le_mul_of_nonneg_right hlx hy
  have q := mul_le_mul_of_nonneg_left hly hx
  have u := mul_le_mul_of_nonneg_left rest hl
  have v := mul_le_mul_of_nonneg_right hxM hLoss
  nlinarith only [p,q,u,v]

theorem kemeny_lower_of_near_clique_corridor (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hc : G.Connected) (A B : Finset V) (x : V) (D : ℕ) (hd : 0<D) (dist : IsSetDistance G A B D) :
    let n : ℝ := Fintype.card V
    let e := corridorSpare n A.card B.card D
    effectiveBridges n A.card B.card D *
      ((stableSideMass A.card B.card (lostSlots G A) (lostSlots G B)-(3*n+n*e))/2) ≤ randomTarget (ofGraph G hc) x := by
  classical
  obtain ⟨⟨a,ha,b,hb,hD⟩,hmin⟩ := dist
  obtain ⟨p,_,hp⟩ := hc.exists_path_of_dist a b
  have plen : p.length=D := hp.trans hD.symm
  have shortest (s) (hs : s∈A) (t) (ht : t∈B) : p.length≤G.dist s t := by rw [plen]; exact hmin s hs t ht
  let I := corridorInterior p
  let U := (A∪B)∪I
  let E := Uᶜ
  let N := ofGraph G hc
  let d := degreeMass N
  let n : ℝ := Fintype.card V
  let l := stableSideMass A.card B.card (lostSlots G A) (lostSlots G B)
  let g := effectiveBridges n A.card B.card D
  obtain ⟨ab,di,_,pc⟩ := actual_corridor_partition A B p ha hb shortest (by omega)
  have cap : E.card+A.card+B.card+(D-1)=Fintype.card V := by simpa only [E,U,I,plen] using pc
  have spare : corridorSpare n A.card B.card D = (E.card:ℝ) := by
    have C : E.card+A.card+B.card+D=Fintype.card V+1 := by omega
    have R : (E.card:ℝ)+A.card+B.card+D=(Fintype.card V:ℝ)+1 := by exact_mod_cast C
    dsimp [corridorSpare,n]; linarith only [R]
  have gg : g = ((D-2-2*E.card:ℕ):ℝ) := by
    dsimp only [g,effectiveBridges]; rw [spare]
    by_cases h : 2+2*E.card ≤ D
    · have hR : (2:ℝ)+2*(E.card:ℝ) ≤ D := by exact_mod_cast h
      rw [max_eq_right (by linarith only [hR])]
      have hn : D-2-2*E.card + (2+2*E.card) = D := by omega
      have H : ((D-2-2*E.card:ℕ):ℝ)+(2+2*(E.card:ℝ))=D := by exact_mod_cast hn
      linarith only [H]
    · have hR : (D:ℝ) ≤ 2+2*(E.card:ℝ) := by exact_mod_cast (show D≤2+2*E.card by omega)
      rw [max_eq_left (by linarith only [hR]),show D-2-2*E.card=0 by omega,Nat.cast_zero]
  have cover (v : V) : v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤p.length, v=p.getVert i := by
    by_cases h : v∈U
    · rcases mem_union.mp h with ab|hi
      · exact (mem_union.mp ab).elim Or.inl (fun hb => Or.inr (Or.inl hb))
      · obtain ⟨i,_,hi,eq⟩ := (mem_corridorInterior p v).mp hi
        exact Or.inr (Or.inr (Or.inr ⟨i,hi.le,eq⟩))
    · exact Or.inr (Or.inr (Or.inl (mem_compl.mpr h)))
  have rbound (s) (hs : s∈A) (t) (ht : t∈B) : g ≤ resistance N s t := by
    rw [gg,←plen]; exact resistance_of_shortest_cluster_corridor G hc A B E a b s t p ha hb hs ht shortest cover
  have w := cross_loss (d:=d) (R:=fun _ _ => 0) (R₀:=resistance N) A B g ab (degreeMass_nonneg N)
    (fun s t => by simpa only [mul_zero] using mul_nonneg (mul_nonneg (degreeMass_nonneg N s) (degreeMass_nonneg N t)) (resistance_nonneg N s t))
    (fun s hs t ht => by simpa only [zero_add] using rbound s hs t ht)
    (fun t ht s hs => by rw [zero_add,resistance_symm N t s]; exact rbound s hs t ht)
  have wz : weightedNumerator d (fun _ _ => 0)=0 := by simp [weightedNumerator,weightSum]
  rw [wz] at w
  have mass (C : Finset V) : massOn d C = ((∑ y∈C,G.degree y :ℕ):ℝ) := by
    rw [massOn_finite_set]; simp only [d,N,degreeMass_simple_graph,Nat.cast_sum]
  have hnVol : weightMass d = ((∑ y,G.degree y :ℕ):ℝ) := by simp only [weightMass,d,N,degreeMass_simple_graph,Nat.cast_sum]
  have dg : (∑ y,G.degree y)=(∑ y∈A,G.degree y)+(∑ y∈B,G.degree y)+(∑ y∈I,G.degree y)+(∑ y∈E,G.degree y) := by
    rw [←sum_union ab,←sum_union di]; exact (sum_add_sum_compl U _).symm
  have diSize : (∑ y∈I,G.degree y)≤3*Fintype.card V := interior_degree_le_three_order G p hp
  have deSize : (∑ y∈E,G.degree y)≤Fintype.card V*E.card := calc
    _ ≤ ∑ _y∈E,Fintype.card V := sum_le_sum (fun y _ => (G.degree_lt_card_verts y).le)
    _ = _ := by simp [Nat.mul_comm]
  have nonneg : massOn d A+massOn d B ≤ weightMass d := by
    rw [mass,mass,hnVol]; exact_mod_cast (show (∑ y∈A,G.degree y)+(∑ y∈B,G.degree y)≤∑ y,G.degree y by omega)
  have rest : weightMass d ≤ massOn d A+massOn d B+(3*n+n*E.card) := by
    rw [mass,mass,hnVol]; dsimp only [n]; exact_mod_cast (show (∑ y,G.degree y)≤ (∑ y∈A,G.degree y)+(∑ y∈B,G.degree y)+(3*Fintype.card V+Fintype.card V*E.card) by omega)
  have Mpos : 0<weightMass d := volume_pos N
  have zA : 0≤massOn d A := by rw [mass]; positivity
  have zB : 0≤massOn d B := by rw [mass]; positivity
  have lower (C : Finset V) : (C.card:ℝ)^2-(lostSlots G C:ℝ) ≤ massOn d C := by
    rw [mass]; have H : (C.card:ℝ)^2 ≤ ((∑y∈C,G.degree y:ℕ):ℝ)+(lostSlots G C:ℝ) := by exact_mod_cast cell_mass_plus_loss G C
    linarith
  have hla : l≤massOn d A := max_le zA ((min_le_left ..).trans (lower A))
  have hlb : l≤massOn d B := max_le zB ((min_le_right ..).trans (lower B))
  have share := cross_share_lower zA zB Mpos (show 0≤l from le_max_left ..) hla hlb nonneg rest
  have bound : g*(massOn d A*massOn d B/weightMass d) ≤ randomTarget N x := by
    rw [kemeny_eq_weighted_resistance,weightedK,← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right Mpos).mpr (by linarith only [w])
  change g*((l-(3*n+n*corridorSpare n A.card B.card D))/2) ≤ _
  rw [spare]
  exact (mul_le_mul_of_nonneg_left share (show 0≤g from le_max_left ..)).trans bound

#print axioms cell_mass_plus_loss
#print axioms interior_degree_le_three_order
#print axioms kemeny_lower_of_near_clique_corridor
end KiwiLean.S0007

/-! Sufficiency of the almost-clique and separation condition for
arbitrary connected graph families, with actual simple-random-walk
Kemeny constants, no maximizer assumption, and the sharp constant 1/54. -/
namespace KiwiLean.S0007
open Finset Filter Electrical
open scoped Topology
universe u

noncomputable def stableLowerUnit (a b d la lb t : ℝ) : ℝ :=
  let r := 1+t-a-b-d
  max 0 (d-2*t-2*r) * ((max 0 (min (a^2-la) (b^2-lb))-(3*t+r))/2)

private theorem stableLower_scale {n : ℝ} (hn : 0<n) (a b d la lb : ℝ) :
    stableLowerUnit (a/n) (b/n) (d/n) (la/n^2) (lb/n^2) (1/n) =
      (effectiveBridges n a b d *((stableSideMass a b la lb-(3*n+n*corridorSpare n a b d))/2))/n^3 := by
  have en : 1+1/n-a/n-b/n-d/n=corridorSpare n a b d/n := by dsimp [corridorSpare]; field_simp
  have gp : max 0 (d/n-2*(1/n)-2*(corridorSpare n a b d/n)) = effectiveBridges n a b d/n := by
    rw [effectiveBridges,←max_div_div_right hn.le,zero_div]; congr 1; ring
  have hdiv (x u : ℝ) : (x/n)^2-u/n^2=(x^2-u)/n^2 := by rw [div_pow,sub_div]
  have sp : max 0 (min ((a/n)^2-la/n^2) ((b/n)^2-lb/n^2))=stableSideMass a b la lb/n^2 := by
    rw [stableSideMass,hdiv,hdiv,min_div_div_right (sq_nonneg n),←max_div_div_right (sq_nonneg n),zero_div]
  dsimp only [stableLowerUnit]; rw [en,gp,sp]; field_simp

private theorem stableLowerUnit_limit (a b d la lb t : ℕ→ℝ)
    (ha : Tendsto a atTop (𝓝 (1/3))) (hb : Tendsto b atTop (𝓝 (1/3)))
    (hd : Tendsto d atTop (𝓝 (1/3))) (hla : Tendsto la atTop (𝓝 0))
    (hlb : Tendsto lb atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun i => stableLowerUnit (a i) (b i) (d i) (la i) (lb i) (t i)) atTop (𝓝 (1/54)) := by
  have z : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have o : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have R := (((o.add ht).sub ha).sub hb).sub hd
  have g := z.max ((hd.sub (ht.const_mul 2)).sub (R.const_mul 2))
  have l := z.max (((ha.pow 2).sub hla).min ((hb.pow 2).sub hlb))
  have H := g.mul ((l.sub ((ht.const_mul 3).add R)).div_const 2)
  convert H using 1 <;> norm_num [stableLowerUnit]

/-- An upper envelope on each graph individually. No assumption of exact
or near extremality enters here. -/
theorem all_graph_normalized_upper {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (x : V) :
    let n : ℝ := Fintype.card V
    randomTarget (ofGraph G hc) x/n^3 ≤ 1/54+5/Real.sqrt n+1/n := by
  let n : ℝ := Fintype.card V
  let z := Real.sqrt n
  let h := ⌈z⌉₊
  have np : 0<n := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α:=V)
  have zp : 0<z := Real.sqrt_pos.mpr np
  have ze : z^2=n := Real.sq_sqrt np.le
  have zh : z≤h := Nat.le_ceil _
  have hp : (0:ℝ)<h := zp.trans_le zh
  have hz : (h:ℝ) ≤ z+1 := (Nat.ceil_lt_add_one zp.le).le
  have raw := arbitrary_graph_threshold_upper G hc x h (by exact_mod_cast hp)
  have hn : n≠0 := np.ne'
  have hh : (h:ℝ)≠0 := hp.ne'
  have hi : randomTarget (ofGraph G hc) x/n^3 ≤ 1/54+(h:ℝ)/n+25/(8*(h:ℝ)) := calc
    _ ≤ (n^3/54+n^2*h+25*n^3/(8*(h:ℝ)))/n^3 := div_le_div_of_nonneg_right raw (pow_nonneg np.le _)
    _ = _ := by field_simp
  have rat : (h:ℝ)/n ≤ 1/z+1/n := calc
    _ ≤ (z+1)/n := div_le_div_of_nonneg_right hz np.le
    _ = _ := by field_simp [hn,zp.ne']; nlinarith only [ze]
  have rat' : (25:ℝ)/(8*(h:ℝ)) ≤ 25/(8*z) := by
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left zh (by norm_num))
  change randomTarget (ofGraph G hc) x/n^3 ≤ 1/54+5/z+1/n
  have eq : (25:ℝ)/(8*z)=(25/8)*(1/z) := by ring
  have pos : 0 < 1/z := by positivity
  rw [eq] at rat'
  nlinarith only [hi,rat,rat',pos,show 5/z=5*(1/z) by ring]

theorem stability_sufficiency {V : ℕ → Type u} [∀ i,Fintype (V i)] [∀ i,DecidableEq (V i)]
    [∀ i,Nontrivial (V i)] (G : (i : ℕ) → SimpleGraph (V i)) [∀ i,DecidableRel (G i).Adj]
    (hc : ∀ i,(G i).Connected) (start : ∀ i,V i)
    (orderInf : Tendsto (fun i => Fintype.card (V i)) atTop atTop) (shape : NearCliquePair G) :
    Tendsto (fun i => randomTarget (ofGraph (G i) (hc i)) (start i)/(Fintype.card (V i):ℝ)^3) atTop (𝓝 (1/54:ℝ)) := by
  let n (i : ℕ) : ℝ := Fintype.card (V i)
  have np (i : ℕ) : 0<n i := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α:=V i)
  have nInf : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp orderInf
  have inv : Tendsto (fun i => (1:ℝ)/n i) atTop (𝓝 0) := by simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp nInf
  have sqrtInv : Tendsto (fun i => (Real.sqrt (n i))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp nInf)
  have low := stableLowerUnit_limit _ _ _ _ _ _ shape.leftSize shape.rightSize shape.distance shape.leftMissing shape.rightMissing inv
  have up : Tendsto (fun i => (1/54:ℝ)+5/Real.sqrt (n i)+1/n i) atTop (𝓝 (1/54)) := by
    have H := ((tendsto_const_nhds (x := (1/54:ℝ))).add (sqrtInv.const_mul 5)).add inv
    simpa only [div_eq_mul_inv,one_mul,mul_zero,add_zero] using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low up
  · have pd := shape.distance.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1/3))
    filter_upwards [shape.geometry,pd] with i hg hp
    have pos : 0<shape.sep i := Nat.pos_of_ne_zero (fun he => by simp [he] at hp)
    rw [stableLower_scale (np i)]
    exact div_le_div_of_nonneg_right (kemeny_lower_of_near_clique_corridor (G i) (hc i) _ _ (start i) (shape.sep i) pos hg.2) (pow_nonneg (np i).le _)
  · exact Eventually.of_forall (fun i => all_graph_normalized_upper (G i) (hc i) (start i))

#print axioms all_graph_normalized_upper
#print axioms stability_sufficiency
end KiwiLean.S0007
