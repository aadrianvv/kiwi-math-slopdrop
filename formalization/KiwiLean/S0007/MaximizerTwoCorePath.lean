import KiwiLean.S0007.MaximizerBestCut
import KiwiLean.S0007.TwoCoreGeodesic

/-! Compose the winning-edge fibers with an actual shortest walk in the
original graph. The selected labels, vertices, path and omitted set are
existential conclusions, not graph assumptions. -/
namespace KiwiLean.S0007
noncomputable section
open Finset Electrical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

abbrev activeCellSizes (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) :=
  fun i : (heavyGraph G h).ConnectedComponent ↦ (activeSize G h i:ℝ)

abbrev heavyCellWeights (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ) :=
  pushWeight (clusterMap G h) (fun i ↦ if h≤G.degree i then (G.degree i:ℝ) else 0)

/-- Concretely indexed path data. The reverse-orientation inequalities are
included for applying the same switching theorem to the opposite end. -/
structure PhysicalCorePath (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (q : ℝ) (h : ℕ) (L : Finset (heavyGraph G h).ConnectedComponent)
    (α β : (heavyGraph G h).ConnectedComponent) {u v : V} (p : G.Walk u v) : Prop where
  left_mem : u∈clusterFiber G h α
  right_mem : v∈clusterFiber G h β
  left_active : clusterActive G h α
  right_active : clusterActive G h β
  left_card : ((clusterFiber G h α).card:ℝ)=activeCellSizes G h α
  right_card : ((clusterFiber G h β).card:ℝ)=activeCellSizes G h β
  weight_sq : ∀ i,heavyCellWeights G h i≤(activeCellSizes G h i)^2
  pair : DenseCutPair q (Fintype.card V) (activeCellSizes G h) (heavyCellWeights G h)
    (volume (ofGraph G hc)) L α β
  length_dist : p.length=G.dist u v
  minimal : ∀ i∈clusterFiber G h α,∀ j∈clusterFiber G h β,p.length≤G.dist i j
  reverse_minimal : ∀ j∈clusterFiber G h β,∀ i∈clusterFiber G h α,p.reverse.length≤G.dist j i
  count : let A := clusterFiber G h α; let B := clusterFiber G h β
    ((A∪B)∪corridorInterior p)ᶜ.card+A.card+B.card+(p.length-1)=Fintype.card V
  length_lower : 332*(Fintype.card V:ℝ)/1000≤p.length
  omitted_le : let A := clusterFiber G h α; let B := clusterFiber G h β
    (((A∪B)∪corridorInterior p)ᶜ.card:ℝ)≤655*q^2
  reverse_omitted_le : let A := clusterFiber G h α; let B := clusterFiber G h β
    (((B∪A)∪corridorInterior p.reverse)ᶜ.card:ℝ)≤655*q^2
  cross_resistance : let A := clusterFiber G h α; let B := clusterFiber G h β
    ∀ i∈A,∀ j∈B,((p.length-2-2*((A∪B)∪corridorInterior p)ᶜ.card:ℕ):ℝ)≤resistance (ofGraph G hc) i j

/-- Output also retains the concrete quotient edge for later cut-mass bounds. -/
def HasActualTwoCorePath (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (x : V) (q : ℝ) (h : ℕ) : Prop :=
  let Q := (heavyGraph G h).ConnectedComponent
  ∃ (T : SimpleGraph Q) (dT : DecidableRel T.Adj),
    letI := dT
    ∃ (e : Sym2 Q) (α β : Q) (u v : V) (p : G.Walk u v),
      T.IsTree ∧ e∈T.edgeFinset ∧ (T.edgeFinset.card:ℝ)-p.length≤123*q^2 ∧
      PhysicalCorePath G hc q h (rootSide T (clusterMap G h x) e) α β p

/-- The selected two-dense-cell certificate produces a shortest path with
at most `655*sqrt n` omitted vertices and length at least `.332*n`. -/
theorem actual_two_core_path_of_cut (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x)
    (cut : NearmaxCutCertificate G hc x q h) : HasActualTwoCorePath G hc x q h := by
  classical
  let n : ℝ := Fintype.card V
  let a := activeCellSizes G h
  let W := heavyCellWeights G h
  let s := ∑ i,a i
  have qp : 0<q := by linarith only [hq]
  have hh : 0<h := by exact_mod_cast ((sq_pos_of_pos qp).trans_le hH)
  obtain ⟨T,dec,rest⟩ := cut
  let : DecidableRel T.Adj := dec
  obtain ⟨e,α,β,hTree,he,hct,hs,hsn,hk,_,hM,hMM,hall,snear,_,_,tB,_,hα,hβ,cα,cβ,pair⟩ := rest
  let A := clusterFiber G h α
  let B := clusterFiber G h β
  obtain ⟨u,hu,v,hv,p,hp,hmin,hcount,hupp,hres⟩ := two_heavy_cells_geodesic G hc h hh α β pair.distinct x
  let O := ((A∪B)∪corridorInterior p)ᶜ
  let X := cellRemainder a α β
  have uv : u≠v := by
    rintro rfl
    exact pair.distinct (((mem_clusterFiber G h).mp hu).symm.trans ((mem_clusterFiber G h).mp hv))
  have dpos : 0<p.length := by
    rw [hp]; exact Nat.pos_of_ne_zero (fun hz ↦ uv (hc.dist_eq_zero_iff.mp hz))
  have dR : 1≤(p.length:ℝ) := by exact_mod_cast dpos
  have ncount : O.card+A.card+B.card+(p.length-1)=Fintype.card V := hcount
  have cR : (O.card:ℝ)+(A.card:ℝ)+(B.card:ℝ)+((p.length:ℝ)-1)=n := by
    have H := congrArg (fun z : ℕ ↦ (z:ℝ)) ncount
    simpa only [Nat.cast_add,Nat.cast_sub (show 1≤p.length from dpos),Nat.cast_one] using H
  change (A.card:ℝ)=a α at cα
  change (B.card:ℝ)=a β at cβ
  rw [cα,cβ] at cR
  have size : a α+a β+X=s := by dsimp only [s,X,cellRemainder]; ring
  obtain ⟨td,om,dl⟩ := long_corridor_few_omissions hq hn hH hH' hs hsn hk hct snear
    pair.budget_lower hM.le hMM (hall α).1 (hall β).1 pair.remaining_nonneg pair.remaining_le size
    pair.remaining_mass pair.cross_le dR cR tB hlower hupp
  have revMin (j) (hj : j∈B) (i) (hi : i∈A) : p.reverse.length≤G.dist j i := by
    rw [SimpleGraph.Walk.length_reverse,SimpleGraph.dist_comm (G:=G) (u:=j) (v:=i)]; exact hmin i hi j hj
  have revCount := (actual_corridor_partition B A p.reverse hv hu revMin (by simpa using dpos)).2.2.2
  have revCard : ((B∪A)∪corridorInterior p.reverse)ᶜ.card=O.card := by
    rw [SimpleGraph.Walk.length_reverse] at revCount
    omega
  refine ⟨T,dec,e,α,β,u,v,p,hTree,he,td,?_⟩
  exact {
    left_mem := hu
    right_mem := hv
    left_active := hα
    right_active := hβ
    left_card := cα
    right_card := cβ
    weight_sq := fun i ↦ (hall i).2.2
    pair := pair
    length_dist := hp
    minimal := hmin
    reverse_minimal := revMin
    count := hcount
    length_lower := by linarith only [dl]
    omitted_le := om
    reverse_omitted_le := by change ((((B∪A)∪corridorInterior p.reverse)ᶜ.card):ℝ)≤_; rw [revCard]; exact om
    cross_resistance := hres }

theorem actual_nearmax_two_core_path_at_scale (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (q : ℝ) (h : ℕ) (hq : 10^10≤q)
    (hn : (Fintype.card V:ℝ)=q^4) (hH : q^2≤h) (hH' : (h:ℝ)≤q^2+1)
    (hlower : (Fintype.card V:ℝ)^3/54-(Fintype.card V:ℝ)^2/3≤randomTarget (ofGraph G hc) x) :
    HasActualTwoCorePath G hc x q h :=
  actual_two_core_path_of_cut G hc x q h hq hn hH hH' hlower
    (actual_best_cut_cells_at_scale G hc x q h hq hn hH hH' hlower)

/-- Reusable explicit canonical scale for the cutoff and local thresholds. -/
theorem canonical_kemeny_scale {n : ℝ} (hn : 10^40≤n) :
    let q := Real.sqrt (Real.sqrt n); let h := ⌈Real.sqrt n⌉₊
    10^10≤q ∧ n=q^4 ∧ q^2≤h ∧ (h:ℝ)≤q^2+1 ∧ 0<h := by
  let r := Real.sqrt n
  let q := Real.sqrt r
  have rp : 0≤r := Real.sqrt_nonneg _
  have qp : 0≤q := Real.sqrt_nonneg _
  have r2 : r^2=n := Real.sq_sqrt (by linarith only [hn])
  have q2 : q^2=r := Real.sq_sqrt rp
  have rlower : 10^20≤r := by
    apply (sq_le_sq₀ (by norm_num) rp).mp
    calc (10^20:ℝ)^2=10^40 := by norm_num
         _≤n := hn
         _=r^2 := r2.symm
  have qlower : 10^10≤q := by
    apply (sq_le_sq₀ (by norm_num) qp).mp
    calc (10^10:ℝ)^2=10^20 := by norm_num
         _≤r := rlower
         _=q^2 := q2.symm
  have ord : n=q^4 := by calc n=r^2 := r2.symm
                              _=(q^2)^2 := congrArg (·^2) q2.symm
                              _=q^4 := by ring
  change 10^10≤q ∧ n=q^4 ∧ q^2≤⌈r⌉₊ ∧ (⌈r⌉₊:ℝ)≤q^2+1 ∧ 0<⌈r⌉₊
  refine ⟨qlower,ord,by rw [q2];exact Nat.le_ceil _,by rw [q2];exact (Nat.ceil_lt_add_one rp).le,?_⟩
  have z : 0<(⌈r⌉₊:ℝ) := (by linarith only [rlower] : 0<r).trans_le (Nat.le_ceil r)
  exact_mod_cast z

/-- A genuine global maximizer, with canonical threshold and no
assumptions about its shape, has a long path between its winning fibers. -/
theorem global_maximizer_has_two_core_path (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (x : V) (hn : 10^40≤Fintype.card V)
    (hm : IsGlobalKemenyMaximizer G hc x) :
    HasActualTwoCorePath G hc x (Real.sqrt (Real.sqrt (Fintype.card V))) ⌈Real.sqrt (Fintype.card V:ℝ)⌉₊ := by
  obtain ⟨hq,hN,hh,hh',_⟩ := canonical_kemeny_scale (show 10^40≤(Fintype.card V:ℝ) by exact_mod_cast hn)
  exact actual_nearmax_two_core_path_at_scale G hc x _ _ hq hN hh hh'
    (true_maximizer_comparison_lower G hc x (by omega) hm)

#print axioms actual_two_core_path_of_cut
#print axioms global_maximizer_has_two_core_path
end
end KiwiLean.S0007
