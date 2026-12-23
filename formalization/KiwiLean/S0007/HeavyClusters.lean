import KiwiLean.S0007.CorridorGeodesics
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! The components of the heavy-incident-edge subgraph are exactly the
neighborhood clusters (with an additional singleton for every uncovered
light vertex). A double count of incidences on a geodesic gives a short
direct bound for the diameter of *every* component. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (h : ℕ)

def heavyGraph : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (h ≤ G.degree x ∨ h ≤ G.degree y)
  symm := ⟨fun _ _ a ↦ ⟨a.1.symm,a.2.symm⟩⟩
  loopless := ⟨fun _ a ↦ a.1.ne rfl⟩

instance heavyAdjDec : DecidableRel (heavyGraph G h).Adj :=
  fun i j ↦ inferInstanceAs (Decidable (G.Adj i j ∧ (h≤G.degree i ∨ h≤G.degree j)))

abbrev clusterMap := (heavyGraph G h).connectedComponentMk

def clusterFiber (q : (heavyGraph G h).ConnectedComponent) : Finset V := by
  classical
  exact univ.filter (fun v ↦ clusterMap G h v=q)

@[simp] lemma mem_clusterFiber {q} {x : V} :
    x∈clusterFiber G h q ↔ clusterMap G h x=q := by classical simp [clusterFiber]

lemma heavy_neighbors_in_fiber (u : V) (hu : h≤G.degree u) :
    G.neighborFinset u ⊆ clusterFiber G h (clusterMap G h u) := by
  intro v hv
  apply (mem_clusterFiber G h).2
  exact SimpleGraph.ConnectedComponent.sound (G:=heavyGraph G h)
    (SimpleGraph.Adj.reachable (show (heavyGraph G h).Adj v u from
      ⟨((G.mem_neighborFinset _ _).mp hv).symm,Or.inr hu⟩))

lemma heavy_min_fiber {q} {x : V} (hx : x∈clusterFiber G h q) (hh : h≤G.degree x) :
    h ≤ (clusterFiber G h q).card := by
  rw [← (mem_clusterFiber G h).1 hx]
  exact hh.trans (card_le_card (heavy_neighbors_in_fiber G h x hh))

/-- Uniform geodesic bound for a single heavy cluster; no packing certificate
or construction hypotheses. Each removed light-light edge is irrelevant
inside a cluster, each geodesic edge touches a heavy vertex, and any vertex
is adjacent to at most three positions of this geodesic. -/
theorem heavy_fiber_diameter {x y : V} (hxy : clusterMap G h x=clusterMap G h y) :
    h * G.dist x y ≤ 6 * (clusterFiber G h (clusterMap G h x)).card := by
  classical
  let H := heavyGraph G h
  let C := clusterFiber G h (clusterMap G h x)
  obtain ⟨p,_,hlen⟩ := (SimpleGraph.ConnectedComponent.exact hxy).exists_path_of_dist
  let v : Fin (p.length+1) → V := fun i ↦ p.getVert i.val
  let wt : Fin (p.length+1) → ℕ := fun i ↦ if h ≤ G.degree (v i) then 1 else 0
  have hedge (i : Fin p.length) : 1 ≤ wt i.castSucc + wt i.succ := by
    have e : H.Adj (p.getVert i.val) (p.getVert (i.val+1)) := p.adj_getVert_succ i.isLt
    rcases e.2 with he|he
    · simp [wt,v,he]
    · simp [wt,v,he]
  have hcnt : p.length ≤ 2*∑ i, wt i := by
    have he := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hedge i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one,
      Finset.sum_add_distrib] at he
    have h₀ := Fin.sum_univ_succ wt
    have h₁ := Fin.sum_univ_castSucc wt
    omega
  have loc (i : Fin (p.length+1)) : clusterMap G h x=clusterMap G h (v i) :=
    SimpleGraph.ConnectedComponent.sound (p.take i.val).reachable
  let A (i : Fin (p.length+1)) (z : V) : ℕ := if H.Adj z (v i) then 1 else 0
  have col (z : V) : ∑ i, A i z ≤ 3 := by
    change (∑ i : Fin (p.length+1), if H.Adj z (v i) then (1:ℕ) else 0)≤3
    rw [Finset.sum_boole (R:=ℕ) (fun i ↦ H.Adj z (v i)) univ]
    exact shortest_neighborhood_card p hlen z
  have row (i : Fin (p.length+1)) : h*wt i ≤ ∑ z∈C, A i z := by
    by_cases heavy : h≤G.degree (v i)
    · have hset : C.filter (fun z ↦ H.Adj z (v i))=G.neighborFinset (v i) := by
        ext z
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        constructor
        · intro hz; exact hz.2.1.symm
        · intro hz
          have hm := heavy_neighbors_in_fiber G h (v i) heavy ((G.mem_neighborFinset _ _).2 hz)
          have hh := loc i
          change z∈clusterFiber G h (clusterMap G h x) ∧ _
          rw [hh]
          exact ⟨hm,hz.symm,Or.inr heavy⟩
      change h*(if h≤G.degree (v i) then 1 else 0)≤∑ z∈C,if H.Adj z (v i) then 1 else 0
      rw [ite_eq_left heavy,mul_one,Finset.sum_boole (R:=ℕ) (fun z ↦ H.Adj z (v i)) C,
        hset,G.card_neighborFinset_eq_degree]
      exact heavy
    · simp [wt,heavy]
  have hdeg : h*∑ i, wt i ≤ 3*C.card := by
    calc
      _ = ∑ i,h*wt i := Finset.mul_sum ..
      _ ≤ ∑ i,∑ z∈C,A i z := Finset.sum_le_sum fun i _ ↦ row i
      _ = ∑ z∈C,∑ i,A i z := Finset.sum_comm
      _ ≤ ∑ _z∈C,3 := Finset.sum_le_sum fun z _ ↦ col z
      _ = _ := by simp [Nat.mul_comm]
  have hle : H≤G := fun _ _ he ↦ he.1
  have hdist : G.dist x y≤p.length := by simpa using G.dist_le (p.mapLe hle)
  calc
    _ ≤ h*(2*∑ i,wt i) := Nat.mul_le_mul_left _ (hdist.trans hcnt)
    _ = 2*(h*∑ i,wt i) := by ring
    _ ≤ 2*(3*C.card) := Nat.mul_le_mul_left _ hdeg
    _ = _ := by dsimp [C]; ring

/-- Absence of heavy vertices leaves a singleton component, not an
extra contracted light path. -/
theorem inactive_fiber_singleton (q : (heavyGraph G h).ConnectedComponent)
    (hx : ∀ x∈clusterFiber G h q, ¬h≤G.degree x) :
    (clusterFiber G h q).card = 1 := by
  classical
  induction q using SimpleGraph.ConnectedComponent.ind with
  | h x =>
    have hset : clusterFiber G h (clusterMap G h x)={x} := by
      ext y
      simp only [mem_clusterFiber,Finset.mem_singleton]
      constructor
      · intro hh
        by_contra hne
        let H := heavyGraph G h
        have reach : H.Reachable y x := SimpleGraph.ConnectedComponent.exact hh
        obtain ⟨z,e⟩ := (H.degree_pos_iff_exists_adj y).mp (reach.degree_pos_left hne)
        have hzy : clusterMap G h z=clusterMap G h y :=
          SimpleGraph.ConnectedComponent.sound e.symm.reachable
        rcases e.2 with h₁|h₂
        · exact hx _ ((mem_clusterFiber G h).2 hh) h₁
        · exact hx _ ((mem_clusterFiber G h).2 (hzy.trans hh)) h₂
      · rintro rfl; rfl
    simp [hset]

#print axioms heavy_fiber_diameter
#print axioms inactive_fiber_singleton
end
end KiwiLean.S0007
