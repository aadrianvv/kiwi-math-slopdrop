import KiwiLean.R552.BlockUnion
import KiwiLean.R552.FreeGraph

/-! # Exact and quantitative induced-path witnesses

With no triangle, the R549 closed-block condition is precisely absence
of induced paths on four vertices. For an individual vertex outside a
block, the common-neighbor defect yields at least d−1 ordered paths
through it, unless it lies on a triangle. This is the finite witness in
the cubic comparison.
-/

set_option autoImplicit false
open Set Finset SimpleGraph
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} {G : SimpleGraph V}

structure InducedP4 (G : SimpleGraph V) (b a v w : V) : Prop where
  ba : G.Adj b a
  av : G.Adj a v
  vw : G.Adj v w
  bv : ¬ G.Adj b v
  aw : ¬ G.Adj a w
  bw : ¬ G.Adj b w

namespace InducedP4
variable {b a v w : V} (h : InducedP4 G b a v w)
include h
theorem b_ne_v : b ≠ v := fun e => h.bw (e ▸ h.vw)
theorem a_ne_w : a ≠ w := fun e => h.bw (e ▸ h.ba)
theorem b_ne_w : b ≠ w := fun e => h.aw (e ▸ h.ba.symm)
end InducedP4

abbrev PathWitness (G : SimpleGraph V) := ∃ b a v w, InducedP4 G b a v w

lemma pathWitness_of_neighborhoodPair (ht : ¬ KiwiLean.R549.TriangleWitness G)
    (h : KiwiLean.R549.NeighborhoodPairWitness G) : PathWitness G := by
  obtain ⟨u,v,a,b,_,hn,ha,hb,hab⟩ := h
  rcases ha with hua | hva <;> rcases hb with hub | hvb
  · exact (ht ⟨u,a,b,hua,hub,hab⟩).elim
  · exact ⟨u,a,b,v,⟨hua,hab,hvb.symm,fun hub => ht ⟨u,a,b,hua,hub,hab⟩,
      fun hav => ht ⟨v,a,b,hav.symm,hvb,hab⟩,hn⟩⟩
  · exact ⟨u,b,a,v,⟨hub,hab.symm,hva.symm,fun hua => ht ⟨u,a,b,hua,hub,hab⟩,
      fun hbv => ht ⟨v,a,b,hva,hbv.symm,hab⟩,hn⟩⟩
  · exact (ht ⟨v,a,b,hva,hvb,hab⟩).elim

lemma neighborhoodPair_of_pathWitness (h : PathWitness G) :
    KiwiLean.R549.NeighborhoodPairWitness G := by
  obtain ⟨b,a,v,w,h⟩ := h
  exact ⟨b,w,a,v,h.b_ne_w,h.bw,Or.inl h.ba,Or.inr h.vw.symm,h.av⟩

variable [Fintype V] [DecidableRel G.Adj]

theorem balancedBlocks_iff_noPaths {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d) :
    KiwiLean.R549.BalancedBipartiteBlocks G d ↔
      (¬ KiwiLean.R549.TriangleWitness G) ∧ (¬ PathWitness G) := by
  rw [KiwiLean.R549.balancedBlocks_iff_noWitnesses hd hr]
  exact ⟨fun h => ⟨h.1,fun hp => h.2 (neighborhoodPair_of_pathWitness hp)⟩,
    fun h => ⟨h.1,fun hp => h.2 (pathWitness_of_neighborhoodPair h.1 hp)⟩⟩

/-- If every other vertex sharing a neighbor of a has the same
neighborhood, its component is a closed complete bipartite block. -/
theorem balancedBlock_of_shared {a : V} {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    (h : ∀ w v, G.Adj a v → G.Adj w v → G.neighborFinset w = G.neighborFinset a) :
    ∃ S T : Finset V, a ∈ S ∧ KiwiLean.R549.BipartiteBlock G d S T := by
  classical
  let T := G.neighborFinset a
  let S := (Finset.univ : Finset V).filter fun w => G.neighborFinset w = T
  have eq (w : V) : w ∈ S ↔ G.neighborFinset w = T := by simp [S]
  have hT : T.card = d := by simp [T,hr.degree_eq]
  have hS (v : V) (hv : v ∈ T) : G.neighborFinset v = S := by
    ext w
    rw [eq,G.mem_neighborFinset]
    have hav := (G.mem_neighborFinset _ _).mp hv
    exact ⟨fun hvw => h w v hav hvw.symm,fun he =>
      ((G.mem_neighborFinset _ _).mp (he.symm ▸ hv)).symm⟩
  have hC : S.card = d := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (hT ▸ hd)
    rw [← hS v hv,G.card_neighborFinset_eq_degree,hr.degree_eq]
  refine ⟨S,T,(eq _).mpr rfl,⟨?_,hC,hT,fun v hv => (eq v).mp hv,hS⟩⟩
  exact Finset.disjoint_left.mpr fun w hw hw' =>
    G.notMem_neighborFinset_self w (((eq w).mp hw).symm ▸ hw')

/-- There is a nontrivial common-neighbor deficit at each non-block vertex. -/
theorem exists_moderate_overlap [DecidableEq V] {a : V} {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    (h : ¬ ∃ S T : Finset V, a ∈ S ∧ KiwiLean.R549.BipartiteBlock G d S T) :
    ∃ w, 0 < (G.neighborFinset a ∩ G.neighborFinset w).card ∧
       (G.neighborFinset a ∩ G.neighborFinset w).card < d := by
  classical
  by_contra hb
  apply h (balancedBlock_of_shared hd hr ?_)
  intro w v av wv
  let I := G.neighborFinset a ∩ G.neighborFinset w
  have hm : v ∈ I := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr av,
    (G.mem_neighborFinset _ _).mpr wv⟩
  have hc : d ≤ I.card := Nat.le_of_not_gt (fun hl => hb ⟨w,Finset.card_pos.mpr ⟨v,hm⟩,hl⟩)
  have he (u : V) (hs : I ⊆ G.neighborFinset u) : I = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le hs (by simpa only [G.card_neighborFinset_eq_degree,hr.degree_eq] using hc)
  exact (he w Finset.inter_subset_right).symm.trans (he a Finset.inter_subset_left)

private lemma product_deficit {j d : ℕ} (hj : 0 < j) (hd : j < d) : d-1 ≤ j*(d-j) := by
  have h₁ : 1 + (j-1) = j := by omega
  have h₂ : d-j = 1 + (d-j-1) := by omega
  have h₃ : d-1 = j + (d-j-1) := by omega
  calc
    d-1 = j + (d-j-1) := h₃
    _ ≤ j + j*(d-j-1) := Nat.add_le_add_left
      (Nat.le_mul_of_pos_left _ hj) _
    _ = j*(d-j) := by
      conv_rhs => rw [h₂,Nat.mul_add,Nat.mul_one]

/-- At least `d-1` oriented induced paths `b,a,v,w` through any non-block a
that lies on no triangle. The family has a fixed last vertex `w`. -/
theorem many_centered_paths {a : V} {d : ℕ} (hd : 0 < d) (hr : G.IsRegularOfDegree d)
    (h : ¬ ∃ S T : Finset V, a ∈ S ∧ KiwiLean.R549.BipartiteBlock G d S T)
    (ht : ∀ b v, G.Adj a b → G.Adj a v → ¬ G.Adj b v) :
    ∃ (w : V) (paths : Finset (V × V)),
      d-1 ≤ paths.card ∧ ∀ p ∈ paths, InducedP4 G p.1 a p.2 w := by
  classical
  obtain ⟨w,hw,hl⟩ := exists_moderate_overlap hd hr h
  let I := G.neighborFinset a ∩ G.neighborFinset w
  let D := G.neighborFinset a \ G.neighborFinset w
  have hN : (G.neighborFinset a).card = d := (G.card_neighborFinset_eq_degree a).trans (hr.degree_eq a)
  have hD : D.card = d-I.card := by
    rw [← hN, Finset.card_sdiff]
    simp only [I,Finset.inter_comm]
  have hPath (b v : V) (hb : b ∈ D) (hv : v ∈ I) : InducedP4 G b a v w := by
    obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hb
    obtain ⟨hv,hvw⟩ := Finset.mem_inter.mp hv
    have hab := (G.mem_neighborFinset _ _).mp hb
    have hav := (G.mem_neighborFinset _ _).mp hv
    have hwv := (G.mem_neighborFinset _ _).mp hvw
    exact ⟨hab.symm,hav,hwv.symm,ht b v hab hav,fun haw => ht w v haw hav hwv,
      fun hbw => hn ((G.mem_neighborFinset _ _).mpr hbw.symm)⟩
  refine ⟨w,D.product I,?_,fun p hp => hPath _ _ (Finset.mem_product.mp hp).1
    (Finset.mem_product.mp hp).2⟩
  change d-1 ≤ (D ×ˢ I).card
  rw [Finset.card_product,hD,mul_comm]
  exact product_deficit hw hl

/-- One selected edge of the induced path witnesses unequal free degrees
at its other edge. This is the strictness input at t=2. -/
theorem inducedP4_freeDegrees [DecidableEq V] {d : ℕ} (hr : G.IsRegularOfDegree d)
    {b a v w : V} (h : InducedP4 G b a v w) :
    let M : Finset (Sym2 V) := {s(b,a)}
    IsMatching G M ∧ Insertable G M s(v,w) ∧
      freeDegree G M v + 1 = d ∧ freeDegree G M w = d := by
  have he : Insertable G ∅ s(b,a) := insertable_mk.mpr ⟨h.ba,by simp [free],by simp [free]⟩
  refine ⟨he.isMatching isMatching_empty,insertable_mk.mpr ⟨h.vw,?_,?_⟩,?_,?_⟩
  · exact mem_free.mpr fun e hm => by
      rw [mem_singleton.mp hm]
      exact fun hv => (Sym2.mem_iff.mp hv).elim h.b_ne_v.symm h.av.ne.symm
  · exact mem_free.mpr fun e hm => by
      rw [mem_singleton.mp hm]
      exact fun hw => (Sym2.mem_iff.mp hw).elim h.b_ne_w.symm h.a_ne_w.symm
  · simpa [freeDegree_empty,hr.degree_eq,show ¬ G.Adj v b from fun h' => h.bv h'.symm,h.av.symm]
      using degree_two_insert G (M := ∅) (u := v) he
  · simpa [freeDegree_empty,hr.degree_eq,show ¬ G.Adj w b from fun h' => h.bw h'.symm,
      show ¬ G.Adj w a from fun h' => h.aw h'.symm]
      using degree_two_insert G (M := ∅) (u := w) he

end KiwiLean.R552
