import KiwiLean.S0007.ClusterStats
import KiwiLean.S0007.ProjectObjective
import KiwiLean.S0007.NetworkBounds

/-! A finite, uniform global upper bound for genuine simple random walk,
via canonical degree clusters. No diameter, partition, resistance, cut
weight, or mass assumption on the input graph. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Nontrivial V] in
private lemma graph_mass_witness (hc : G.Connected) (i : V) :
    degreeMass (ofGraph G hc) i=(G.degree i:ℝ) := by
  change (∑ j, if G.Adj i j then (1:ℝ) else 0)=_
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  simp

/-- All objects are the canonical heavy-edge components of this very graph.
In particular the sum is over *actual* distinct edges of a quotient tree,
and a near-maximal cut therefore determines two actual disjoint dense cells. -/
theorem actual_tree_cut_witness (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    let Q := (heavyGraph G h).ConnectedComponent
    let f : V → Q := clusterMap G h
    let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
    let s : ℝ := ∑ q,a q
    let n : ℝ := Fintype.card V
    let H : ℝ := h
    let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
    let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
    let W := pushWeight f w
    let M := volume (ofGraph G hc)
    ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
      letI := dT
      T.IsTree ∧ (T.edgeFinset.card:ℝ)+1=n-s+k ∧
      0≤s ∧ s≤n ∧ 0≤k ∧ H*k≤s ∧ 0<M ∧ M≤n^2 ∧
      (∀ q,0≤a q ∧ 0≤W q ∧ W q≤(a q)^2) ∧ weightMass W≤M ∧
      (∀ i j, H*(G.dist i j:ℝ) ≤ H*(T.dist (f i) (f j):ℝ)+6*s) ∧
      (∀ e∈T.edgeFinset, 0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8) ∧
      randomTarget (ofGraph G hc) x ≤
        (∑ e∈T.edgeFinset, massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
        n^2*H+3*n^3/H := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f : V → Q := clusterMap G h
  let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
  let s : ℝ := ∑ q,a q
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
  let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let l : V → ℝ := fun i ↦ if h≤G.degree i then 0 else (G.degree i:ℝ)
  let d := degreeMass (ofGraph G hc)
  let M := weightMass d
  let R := resistance (ofGraph G hc)
  have he : d=w+l := by
    funext i; simp only [d,graph_mass_witness,w,l,Pi.add_apply]
    split <;> simp
  have hw (i) : 0≤w i := by dsimp [w]; split <;> positivity
  have hl (i) : 0≤l i := by dsimp [l]; split <;> positivity
  have ha (q) : 0≤a q := Nat.cast_nonneg _
  have sp : 0≤s := sum_nonneg fun q _ ↦ ha q
  have Hp : 0<H := by dsimp [H]; exact_mod_cast hh
  have np : 0≤n := Nat.cast_nonneg _
  have mpos : 0<M := volume_pos _
  have ltN (i) : (G.degree i:ℝ)≤n := by dsimp [n]; exact_mod_cast (G.degree_lt_card_verts i).le
  have hM : M≤n^2 := by
    calc
      _ = ∑ i,(G.degree i:ℝ) := by simp [M,weightMass,d,graph_mass_witness]
      _ ≤ ∑ _i : V,n := Finset.sum_le_sum fun i _ ↦ ltN i
      _ = n^2 := by simp [n,pow_two]
  have hL : weightMass l ≤ n*H := by
    calc
      _ ≤ ∑ _i : V,H := Finset.sum_le_sum fun i _ ↦ by
        dsimp [l]; split
        · exact Hp.le
        · rename_i hn; dsimp [H]; exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      _ = _ := by simp [n]
  have counts := contracted_counts G h
  have cnt : (Fintype.card Q:ℝ)+s=n+k := by
    dsimp [s,n,k,a]; exact_mod_cast counts.1
  have kbd : H*k≤s := by dsimp [H,k,s,a]; exact_mod_cast counts.2.1
  have sn : s≤n := by dsimp [s,a,n]; exact_mod_cast counts.2.2
  obtain ⟨T,ht,hd⟩ := heavy_metric_tree G h hc hh
  have err (i j) : R i j - (T.dist (f i) (f j):ℝ) ≤ 6*s/H := by
    apply (le_div_iff₀ Hp).2
    have hc' : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
      dsimp [H,s,a,f]; exact_mod_cast hd i j
    have hr := mul_le_mul_of_nonneg_left (resistance_le_graph_distance G hc i j) Hp.le
    change H*R i j ≤ _ at hr
    nlinarith only [hc',hr]
  have wbd (q : Q) : pushWeight f w q≤(a q)^2 := by
    have hsum : pushWeight f w q=∑ i∈clusterFiber G h q,w i := by
      simp [pushWeight,clusterFiber,Finset.sum_filter,f]
    rw [hsum]
    by_cases hact : clusterActive G h q
    · have hsize : a q = (clusterFiber G h q).card := by simp [a,activeSize,hact]
      rw [hsize,pow_two]
      calc
        _ ≤ ∑ _i∈clusterFiber G h q,((clusterFiber G h q).card:ℝ) :=
          Finset.sum_le_sum fun i hi ↦ by
            dsimp [w]; split
            · rename_i hh'
              have hs := card_le_card (heavy_neighbors_in_fiber G h i hh')
              rw [(mem_clusterFiber G h).1 hi] at hs
              exact_mod_cast hs
            · positivity
        _ = _ := by simp
    · have z (i) (hi : i∈clusterFiber G h q) : w i=0 := by
        have hni : ¬h≤G.degree i := fun hi' ↦ hact ⟨i,hi,hi'⟩
        simp [w,hni]
      rw [Finset.sum_eq_zero z]; positivity
  have wmass : weightMass (pushWeight f w) ≤ M := by
    rw [pushWeight_total]
    change weightMass w ≤ weightMass d
    rw [he,weightMass_add]
    linarith [show 0≤weightMass l from sum_nonneg (fun i _ ↦ hl i)]
  have wqp q : 0≤pushWeight f w q := sum_nonneg fun i _ ↦ by
    split <;> first | exact hw i | rfl
  have htcount : (T.edgeFinset.card:ℝ)+1=n-s+k := by
    have hc' : (T.edgeFinset.card:ℝ)+1=Fintype.card Q := by exact_mod_cast ht.card_edgeFinset
    linarith only [hc',cnt]
  have kp : 0≤k := Finset.sum_nonneg fun q _ ↦ Nat.cast_nonneg _
  have distbd (i j) : H*(G.dist i j:ℝ)≤H*(T.dist (f i) (f j):ℝ)+6*s := by
    dsimp [H,s,a,f]; exact_mod_cast hd i j
  let W := pushWeight f w
  have pos (L : Finset Q) : 0≤massOn W L := by
    rw [massOn_sum]; exact sum_nonneg fun q _ ↦ wqp q
  have individual (e : Sym2 Q) :
      0≤massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M ∧
        massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M≤s^2/8 := by
    refine ⟨div_nonneg (mul_nonneg (pos _) (pos _)) mpos.le,?_⟩
    have hh := cut_budget_of_clusters a W ha wqp wbd wmass (rootSide T (f x) e)
    apply (div_le_iff₀ mpos).2
    change _ ≤ s^2/8*M
    change _ ≤ M*s^2/8 at hh
    linarith only [hh]
  have hm' : 0 < weightMass (w+l) := he ▸ mpos
  have wle := projected_cut_sum T ht (f x) w l hw hl f R
    (6*s/H) n (by positivity) np err (fun i j ↦ (resistance_lt_card G hc i j).le) hm'
  rw [← he] at wle
  have wle' : weightedK d R ≤
      (∑ e∈T.edgeFinset,massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+
          (6*s/H)*M/2+n*weightMass l := by
    simpa only [W,M,Finset.sum_div] using wle
  have e₂ := mul_le_mul_of_nonneg_left hL np
  have e₃ : s*M ≤ n^3 := by
    calc
      _ ≤ n*(n^2) := mul_le_mul sn hM mpos.le np
      _ = _ := by ring
  have ej : (6*s/H)*M/2 ≤ 3*n^3/H := by
    field_simp [Hp.ne']; nlinarith only [e₃]
  refine ⟨T,Classical.decRel _,ht,htcount,sp,sn,kp,kbd,mpos,hM,
    fun q ↦ ⟨ha q,wqp q,wbd q⟩,wmass,distbd,fun e _ ↦ individual e,?_⟩
  rw [kemeny_eq_weighted_resistance]
  change weightedK d R ≤ (∑ e∈T.edgeFinset,massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M)+n^2*H+3*n^3/H
  nlinarith only [wle',e₂,ej]

/-- Sharp global finite upper bound, before optimizing s. -/
theorem arbitrary_graph_cluster_upper (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    ∃ s : ℝ, 0≤s ∧ s≤Fintype.card V ∧
      randomTarget (ofGraph G hc) x ≤
        ((Fintype.card V:ℝ)-s)*s^2/8+(Fintype.card V:ℝ)^2*(h:ℝ)+
        25*(Fintype.card V:ℝ)^3/(8*(h:ℝ)) := by
  classical
  let Q := (heavyGraph G h).ConnectedComponent
  let f : V → Q := clusterMap G h
  let a : Q → ℝ := fun q ↦ (activeSize G h q:ℝ)
  let s : ℝ := ∑ q,a q
  let n : ℝ := Fintype.card V
  let H : ℝ := h
  let k : ℝ := ∑ q : Q,(activeFlag G h q:ℝ)
  let w : V → ℝ := fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0
  let W := pushWeight f w
  let M := volume (ofGraph G hc)
  have Hp : 0 < H := by dsimp [H]; exact_mod_cast hh
  have np : 0 ≤ n := Nat.cast_nonneg _
  obtain ⟨T, dt, ht⟩ := actual_tree_cut_witness G hc x h hh
  let : DecidableRel T.Adj := dt
  obtain ⟨_,cnt,sp,sn,_,kbd,_,_,_,_,_,cap,objective⟩ := ht
  let u := fun e ↦ massOn W (rootSide T (f x) e)*massOn W (rootSide T (f x) e)ᶜ/M
  change randomTarget (ofGraph G hc) x ≤ (∑ e∈T.edgeFinset,u e)+n^2*H+3*n^3/H at objective
  change (T.edgeFinset.card:ℝ)+1 = n-s+k at cnt
  change H*k≤s at kbd
  have cap' : (∑ e∈T.edgeFinset,u e) ≤ T.edgeFinset.card*(s^2/8) := by
    calc
      _ ≤ ∑ _e∈T.edgeFinset,s^2/8 := Finset.sum_le_sum fun e he ↦ (cap e he).2
      _ = _ := by simp
  have tbd : (T.edgeFinset.card:ℝ)≤n-s+k := by linarith only [cnt]
  have e₁ := mul_le_mul_of_nonneg_right tbd (sq_nonneg s)
  have K : k≤n/H := (le_div_iff₀ Hp).2 (by nlinarith only [kbd,sn])
  have e₄ : k*s^2 ≤ n/H*n^2 := mul_le_mul K (pow_le_pow_left₀ sp sn 2) (sq_nonneg _) (by positivity)
  have ex : (n/H*n^2)/8 + 3*n^3/H = 25*n^3/(8*H) := by ring
  refine ⟨s,sp,sn,?_⟩
  change randomTarget (ofGraph G hc) x ≤ (n-s)*s^2/8+n^2*H+25*n^3/(8*H)
  rw [← ex]
  nlinarith only [objective,cap',e₁,e₄]

/-- The uniform upper half of the Aldous–Fill leading-constant problem.
The value s=2n/3 is forced by the sharp cubic shape profile. -/
theorem arbitrary_graph_threshold_upper (hc : G.Connected) (x : V) (h : ℕ) (hh : 0<h) :
    randomTarget (ofGraph G hc) x ≤ (Fintype.card V:ℝ)^3/54+
      (Fintype.card V:ℝ)^2*(h:ℝ)+25*(Fintype.card V:ℝ)^3/(8*(h:ℝ)) := by
  obtain ⟨s,hs,_,hb⟩ := arbitrary_graph_cluster_upper G hc x h hh
  let n : ℝ := Fintype.card V
  have hn : 0≤n := Nat.cast_nonneg _
  have e : n^3/54-(n-s)*s^2/8=(3*s-2*n)^2*(3*s+n)/216 := by ring
  have err := mul_nonneg (sq_nonneg (3*s-2*n)) (by linarith : 0≤3*s+n)
  change _≤n^3/54+n^2*(h:ℝ)+25*n^3/(8*(h:ℝ))
  linarith only [hb,e,err]

#print axioms actual_tree_cut_witness
#print axioms arbitrary_graph_threshold_upper
end
end KiwiLean.S0007
