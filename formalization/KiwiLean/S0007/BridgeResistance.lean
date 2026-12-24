import KiwiLean.S0007.KemenyWalk

/-! Any collection of different edges each separating the terminals gives
a corresponding lower bound on effective resistance. This is the electrical
implication behind (2) of the shape manuscript, stated with ordinary graph
edge deletion and reachability rather than an assumed flow bound. -/
open scoped BigOperators
open Finset KiwiLean.S0001
noncomputable section
namespace KiwiLean.S0007.Electrical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)

private lemma flux_single_cross (s t a b : V) (A : Finset V) (hs : s ∈ A)
    (ht : t ∉ A) (ha : a ∈ A) (hb : b ∉ A) (hab : G.Adj a b)
    (honly : ∀ i ∈ A, ∀ j ∉ A, G.Adj i j → i=a ∧ j=b) :
    voltage (ofGraph G hG) s t a-voltage (ofGraph G hG) s t b = 1 := by
  let N := ofGraph G hG
  let v := voltage N s t
  let f := fun i j ↦ N.c i j*(v i-v j)
  have flux := Cut.symm_flux_identity N.c v A N.symm
  change (∑ i ∈ A, Cut.fullL N.c v i) = ∑ i ∈ A, ∑ j ∈ Aᶜ, f i j at flux
  have source : (∑ i ∈ A, Cut.fullL N.c v i) = 1 := by
    simp [v, voltage_laplacian, Cut.cutDelta, Finset.sum_sub_distrib, hs, ht]
  have hzero (i j : V) (hi : i ∈ A) (hj : j ∈ Aᶜ) (h : ¬(i=a ∧ j=b)) : f i j = 0 := by
    have hn : ¬G.Adj i j := fun had ↦ h (honly i hi j (Finset.mem_compl.mp hj) had)
    simp [f,N, ofGraph,hn]
  have lone : (∑ i ∈ A, ∑ j ∈ Aᶜ, f i j) = f a b := by
    rw [Finset.sum_eq_single a]
    · apply Finset.sum_eq_single b
      · intro j hj hjb; exact hzero a j ha hj (by simp [hjb])
      · intro h; exact (h (Finset.mem_compl.mpr hb)).elim
    · intro i hi hia
      exact Finset.sum_eq_zero fun j hj ↦ hzero i j hi hj (by simp [hia])
    · intro h; exact (h ha).elim
  rw [source,lone] at flux
  simpa [f,N,ofGraph,hab,v] using flux.symm

/-- Deleting a separating edge forces a unit voltage drop across it in
one of its two orientations. -/
theorem deleted_bridge_drop (s t a b : V)
    (hd : ¬ (G.deleteEdges {s(a,b)}).Reachable s t) :
    G.Adj a b ∧ |voltage (ofGraph G hG) s t a-voltage (ofGraph G hG) s t b|=1 := by
  classical
  let H := G.deleteEdges {s(a,b)}
  let A := univ.filter (H.Reachable s)
  have memA (i : V) : i ∈ A ↔ H.Reachable s i := by simp [A]
  have hs : s ∈ A := (memA s).2 SimpleGraph.Reachable.rfl
  have ht : t ∉ A := fun h ↦ hd ((memA t).1 h)
  have hn : A ≠ univ := fun h ↦ ht (h ▸ mem_univ t)
  obtain ⟨i,hi,j,hj,hpos⟩ := (ofGraph G hG).connected A ⟨s,hs⟩ hn
  have hadj : G.Adj i j := by
    by_contra h
    simp [ofGraph,h] at hpos
  have cross (u : V) (hu : u ∈ A) (w : V) (hw : w ∉ A) (huv : G.Adj u w) :
      s(u,w) = s(a,b) := by
    by_contra h
    have ha : H.Adj u w := SimpleGraph.deleteEdges_adj.mpr ⟨huv,by simpa using h⟩
    exact hw ((memA w).2 (((memA u).1 hu).trans ha.reachable))
  have hone (u : V) (hu : u ∈ A) (w : V) (hw : w ∉ A) (huv : G.Adj u w) :
      u=i ∧ w=j := by
    have he := Sym2.eq_iff.mp ((cross u hu w hw huv).trans (cross i hi j hj hadj).symm)
    rcases he with he | ⟨huj,_⟩
    · exact he
    · exact (hj (huj ▸ hu)).elim
  have he := flux_single_cross G hG s t i j A hs ht hi hj hadj hone
  rcases Sym2.eq_iff.mp (cross i hi j hj hadj) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨hadj,by rw [he]; norm_num⟩
  · refine ⟨hadj.symm, ?_⟩
    rw [abs_sub_comm,he]
    norm_num

/-- Any finite family of distinct *unordered* edges individually separating
two vertices contributes a unit of resistance per edge. -/
theorem separated_by_many_edges {I : Type*} [Fintype I] (s t : V)
    (a b : I → V) (hn : Function.Injective (fun k ↦ s(a k, b k)))
    (hsep : ∀ k, ¬ (G.deleteEdges {s(a k,b k)}).Reachable s t) :
    (Fintype.card I : ℝ) ≤ resistance (ofGraph G hG) s t := by
  classical
  let N := ofGraph G hG
  let v := voltage N s t
  let F := fun i j ↦ if v i > v j then N.c i j*(v i-v j)^2 else 0
  have hF (i j : V) : 0 ≤ F i j := by
    dsimp only [F]; split <;> first | exact mul_nonneg (N.nonneg _ _) (sq_nonneg _) | rfl
  have sumF : (∑ i, ∑ j, F i j) = resistance N s t := by
    have split (i j : V) : N.c i j*(v i-v j)^2 = F i j+F j i := by
      change _ = (if _ then _ else _) + (if _ then _ else _)
      rcases lt_trichotomy (v i) (v j) with h|h|h
      · simp [h, not_lt.mpr h.le, N.symm j i, sub_sq_comm (v j)]
      · simp [h]
      · simp [h, not_lt.mpr h.le]
    have h := (Cut.fullL_energy N.c N.symm v)
    have hV := voltage_pair N v s t
    change (∑ i, v i * Cut.fullL N.c v i) = resistance N s t - voltage N s t t at hV
    rw [voltage_ground,sub_zero] at hV
    simp_rw [split,Finset.sum_add_distrib] at h
    have hc : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := Finset.sum_comm
    linarith
  let p := fun k ↦ if v (a k) > v (b k) then (a k,b k) else (b k,a k)
  have ep (k : I) : s((p k).1, (p k).2) = s(a k,b k) := by
    dsimp only [p]; split <;> simp [Sym2.eq_swap]
  let e : I ↪ V × V := ⟨p,fun k l h ↦ hn ((ep k).symm.trans
    ((congrArg (fun q : V×V ↦ s(q.1,q.2)) h).trans (ep l)))⟩
  have val (k : I) : F (e k).1 (e k).2 = 1 := by
    obtain ⟨hadj,hv⟩ := deleted_bridge_drop G hG s t (a k) (b k) (hsep k)
    change |v (a k)-v (b k)| = 1 at hv
    by_cases h : v (a k) > v (b k)
    · rw [abs_of_pos (sub_pos.mpr h)] at hv
      change F (p k).1 (p k).2 = _
      simp [p,h,F,hv,N,ofGraph,hadj]
    · have h' : v (a k) < v (b k) := by
        rcases lt_or_eq_of_le (le_of_not_gt h) with hh|hh
        · exact hh
        · rw [hh,sub_self,abs_zero] at hv; norm_num at hv
      rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h')] at hv
      change F (p k).1 (p k).2 = _
      simp [p,h,h',F,hv,N,ofGraph,hadj.symm]
  calc
    (Fintype.card I : ℝ) = ∑ k : I, F (e k).1 (e k).2 := by simp [val]
    _ = ∑ q ∈ univ.map e, F q.1 q.2 := by rw [Finset.sum_map]
    _ ≤ ∑ q : V×V, F q.1 q.2 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun q _ _ ↦ hF q.1 q.2)
    _ = ∑ i, ∑ j, F i j := Fintype.sum_prod_type _
    _ = _ := sumF

#print axioms separated_by_many_edges
end KiwiLean.S0007.Electrical
