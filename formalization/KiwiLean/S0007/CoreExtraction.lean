import KiwiLean.S0007.HeavyClusters
import KiwiLean.S0007.CorridorClique
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max

/-! Move from the mass-extracted dense cells to actual cliques. The deficit
counts missing ordered slots *including self*, so no edge-set convention or
factor two is hidden in the pruning argument. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
open Electrical
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def absent (C : Finset V) (x : V) := C.filter fun y ↦ ¬G.Adj x y
def commonIn (C : Finset V) (x y : V) := C.filter fun z ↦ G.Adj x z ∧ G.Adj y z
def pruned (C : Finset V) (t : ℕ) := C.filter fun x ↦ (absent G C x).card<t

omit [DecidableEq V] in
/-- The gap in squared cluster mass controls the actual missing slots
of its vertex-induced simple graph. -/
theorem missing_slots_cluster (h : ℕ) (q : (heavyGraph G h).ConnectedComponent) :
    let C := clusterFiber G h q
    (∑ x∈C, if h≤G.degree x then G.degree x else 0)+
      (∑ x∈C,(absent G C x).card) ≤ C.card^2 := by
  classical
  let C := clusterFiber G h q
  have point (x) (hx : x∈C) :
      (if h≤G.degree x then G.degree x else 0)+(absent G C x).card≤C.card := by
    have hc := Finset.card_filter_add_card_filter_not (s:=C) (G.Adj x)
    change (C.filter (G.Adj x)).card+(absent G C x).card=C.card at hc
    by_cases heavy : h≤G.degree x
    · have hset : C.filter (G.Adj x)=G.neighborFinset x := by
        ext z
        simp only [mem_filter,SimpleGraph.mem_neighborFinset]
        constructor
        · exact And.right
        · intro hz
          have hh := heavy_neighbors_in_fiber G h x heavy ((G.mem_neighborFinset _ _).2 hz)
          rw [(mem_clusterFiber G h).1 hx] at hh
          exact ⟨hh,hz⟩
      rw [hset,G.card_neighborFinset_eq_degree] at hc
      simpa only [ite_eq_left heavy] using hc.le
    · simp [heavy]; omega
  change _≤C.card^2
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _x∈C,C.card := Finset.sum_le_sum point
    _ = _ := by simp [pow_two]

omit [Fintype V] [DecidableEq V] in
theorem discarded_pruned (C : Finset V) (t : ℕ) :
    t*(C.card-(pruned G C t).card) ≤ ∑ x∈C,(absent G C x).card := by
  classical
  let P := fun x ↦ (absent G C x).card<t
  let B := C.filter fun x ↦ ¬P x
  have h := Finset.card_filter_add_card_filter_not (s:=C) P
  change (pruned G C t).card+B.card=C.card at h
  have hB : C.card-(pruned G C t).card=B.card := by omega
  rw [hB]
  calc
    _ = ∑ _x∈B,t := by simp [Nat.mul_comm]
    _ ≤ ∑ x∈B,(absent G C x).card :=
      Finset.sum_le_sum fun x hx ↦ Nat.le_of_not_gt (Finset.mem_filter.mp hx).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ ↦ Nat.zero_le _)

omit [Fintype V] in
theorem commonIn_card (C : Finset V) (x y : V) :
    C.card ≤ (commonIn G C x y).card+(absent G C x).card+(absent G C y).card := by
  classical
  let P := commonIn G C x y
  let X := absent G C x
  let Y := absent G C y
  have sub : C⊆(P∪X)∪Y := by
    intro z hz
    by_cases h : G.Adj x z
    · by_cases h' : G.Adj y z
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hz,h,h'⟩))
      · exact mem_union_right _ (mem_filter.2 ⟨hz,h'⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hz,h⟩))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- Extend inside the subtype of cliques containing the already proved
seed. No classification or inclusion-maximality assumption on the seed. -/
theorem extend_pruned_clique (C : Finset V) (hC : G.IsClique C) :
    ∃ A : Finset V, C⊆A ∧ G.IsClique A ∧ ∀ z∉A, ∃ y∈A, ¬G.Adj z y := by
  classical
  let F := (univ : Finset (Finset V)).filter fun U ↦ C⊆U ∧ G.IsClique U
  have hn : F.Nonempty := ⟨C,mem_filter.2 ⟨mem_univ _,Subset.rfl,hC⟩⟩
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image F Finset.card hn
  obtain ⟨hCA,cl⟩ := (mem_filter.1 hA).2
  refine ⟨A,hCA,cl,fun z hz ↦ ?_⟩
  by_contra! h
  have hcl : G.IsClique (insert z A : Finset V) := by
    rw [Finset.coe_insert]; exact cl.insert fun y hy _ ↦ h y hy
  have hin : insert z A∈F := mem_filter.2 ⟨mem_univ _,hCA.trans (subset_insert _ _),hcl⟩
  have upper := hmax (insert z A) hin
  rw [card_insert_of_notMem hz] at upper
  omega

/-- Only geometric, degree-volume, and vertex-count inputs to the clique
phase. In particular no pairwise resistance assumption survives, and
the common-neighbor set may use all vertices of the original cell. -/
theorem corridor_pruned_isClique [Nontrivial V] (hc : G.Connected) (A B E : Finset V)
    {a b : V} (p : G.Walk a b) (ha : a∈A) (hb : b∈B)
    (hmin : ∀ i∈A, ∀ j∈B,p.length≤G.dist i j)
    (hcover : ∀ v, v∈A ∨ v∈B ∨ v∈E ∨ ∃ i≤p.length, v=p.getVert i)
    (t k : ℕ) (kp : 0<k) (hs : k+2*t≤A.card)
    (i : V) (hmax : ∀ x y, randomTarget (ofGraph (G ⊔ SimpleGraph.edge x y)
      (hc.mono le_sup_left)) i≤randomTarget (ofGraph G hc) i)
    (hmargin : let N := ofGraph G hc
      let g : ℝ := ((p.length-2-2*E.card:ℕ):ℝ)
      2*(volume N+2)^2 < (k:ℝ)^2*(2*g*massOn (degreeMass N) B-2*randomTarget N i)) :
    G.IsClique (pruned G A t) := by
  intro x hx y hy hxy
  obtain ⟨xA,hx'⟩ := Finset.mem_filter.1 (show x∈pruned G A t from hx)
  obtain ⟨yA,hy'⟩ := Finset.mem_filter.1 (show y∈pruned G A t from hy)
  let C := commonIn G A x y
  have big : k≤C.card := by have := commonIn_card G A x y; dsimp only [C]; omega
  have ne : C.Nonempty := Finset.card_pos.mp (kp.trans_le big)
  let N := ofGraph G hc
  let g : ℝ := ((p.length-2-2*E.card:ℕ):ℝ)
  let margin := 2*g*massOn (degreeMass N) B-2*randomTarget N i
  change 2*(volume N+2)^2 < (k:ℝ)^2*margin at hmargin
  have mpos : 0≤margin := by
    by_contra! h
    have t' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (k:ℝ)) h.le
    nlinarith only [hmargin,t',sq_nonneg (volume N+2)]
  apply force_corridor_edge G hc A B E C (s:=x) (t:=y) p ha hb xA yA hmin hcover i (hmax x y) hxy ne
    (fun z hz ↦ (Finset.mem_filter.1 hz).2.1) (fun z hz ↦ (Finset.mem_filter.1 hz).2.2)
  simpa only [SimpleGraph.dist_self,Nat.cast_zero,sub_zero] using hmargin.trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg k)
      (by exact_mod_cast big : (k:ℝ)≤C.card) 2) mpos)

#print axioms missing_slots_cluster
#print axioms corridor_pruned_isClique
end
end KiwiLean.S0007
