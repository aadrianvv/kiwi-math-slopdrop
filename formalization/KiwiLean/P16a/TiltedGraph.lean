module

public import KiwiLean.P16a.FastBicycle

/-! Extract an edge set just above a target size, reserving room for
the first endpoints and the symbols attached to two colors. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {ι V W C : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq W] [DecidableEq C]

/-- Maximize the number of selected pairs subject to the target and a
linear bound on the number of edges per unit of excess. A fresh bicycle
then crosses the target while preserving the linear bound. -/
theorem tilted_bicycles (a b : ι → V) (P : Finset ι) {v ℓ R s : ℕ} {ρ : ℝ}
    (hv : (vertices a b P).card ≤ v) (hρ : 0 ≤ ρ) (hpow : (v : ℝ) < ρ^ℓ)
    (he : ρ * v + R ≤ (P.card : ℝ))
    (hR : 100*(ℓ+1)*s ≤ R) (hs : 10*(ℓ+1) ≤ s) :
    ∃ Q ⊆ P, R < 2*Q.card ∧ 2*Q.card ≤ R + 8*ℓ+4 ∧
      Q.card + (vertices a b Q).card + s ≤ R := by
  classical
  let M := 4*ℓ+2
  let good (Q : Finset ι) := ∃ g : ℕ, (vertices a b Q).card + g ≤ Q.card ∧ Q.card ≤ M*g
  let F := P.powerset.filter fun Q => 2*Q.card ≤ R ∧ good Q
  have hn : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp,0,?_,by simp⟩⟩
    simp [vertices]
  obtain ⟨Q,hq,hmax⟩ := F.exists_max_image card hn
  obtain ⟨hq,hsize,g,hgain,hcost⟩ := mem_filter.mp hq
  have hsub := mem_powerset.mp hq
  have hlarge : 1 ≤ R := by
    have := Nat.mul_le_mul_left (100*(ℓ+1)) (show 1 ≤ s by omega)
    omega
  have he' : ρ * v + (↑(1:ℕ) : ℝ) ≤ ((P \ Q).card : ℝ) := by
    have h₁ : (((P \ Q).card : ℝ) + Q.card) = P.card := by
      exact_mod_cast card_sdiff_add_card_eq_card hsub
    have h₂ : (Q.card : ℝ) + 1 ≤ R := by exact_mod_cast (show Q.card + 1 ≤ R by omega)
    rw [Nat.cast_one]
    linarith only [h₁,h₂,he]
  have hv' := (card_le_card (vertices_mono a b (sdiff_subset : P \ Q ⊆ P))).trans hv
  obtain ⟨B,hb,hb₁,hb₂⟩ := many_bicycles_fast a b _ hv' hρ hpow he'
  have hu := union_subset hsub (hb.trans sdiff_subset)
  have hc : (Q ∪ B).card = Q.card + B.card :=
    card_union_of_disjoint (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hb h')).2 h)
  have hg : (vertices a b (Q ∪ B)).card + (g+1) ≤ (Q ∪ B).card := by
    rw [hc,vertices_union]
    have := card_union_le (vertices a b Q) (vertices a b B)
    omega
  have hM : (Q ∪ B).card ≤ M*(g+1) := by
    rw [hc,Nat.mul_succ]
    unfold M at *
    omega
  have hlt : R < 2*(Q ∪ B).card := by
    by_contra! h
    have := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr hu,h,g+1,hg,hM⟩)
    omega
  have hg' : 2*s ≤ g+1 := by
    by_contra! h
    have h₀ := hM.trans (Nat.mul_le_mul_left M h.le)
    unfold M at h₀
    linarith only [h₀,hlt,hR,Nat.zero_le s,Nat.zero_le (ℓ*s)]
  exact ⟨Q ∪ B,hu,hlt,by omega,by omega⟩

/-- Select more than R labels of at most two colors, with at least s
places still free in the budget of R endpoint symbols. -/
theorem thin_endpoints_tilted (E : Finset ι) (x : ι → V) (y : ι → W) (c : ι → C)
    {v w k R ℓ s : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 16*(R:ℝ) ≤ colorBound E.card v k)
    (hR : 100*(ℓ+1)*s ≤ R) (hs : 10*(ℓ+1) ≤ s) :
    ∃ A ⊆ E, (A.image c).card ≤ 2 ∧ R < A.card ∧
      (A.image x).card + (A.image y).card + s ≤ R := by
  obtain ⟨P,hP,hpair,hcolors,hgain⟩ := paired_colors E x c hv hk hx hc hn
  have hp : (w:ℝ) < ρ^ℓ := by linarith [Nat.cast_nonneg (α := ℝ) w]
  have he : ρ * w + R ≤ (P.card : ℝ) := by
    linarith only [hw.trans hgain,hr.trans hgain,Nat.cast_nonneg (α := ℝ) P.card]
  have hy' : (vertices (fun p : ι × ι => y p.1) (fun p => y p.2) P).card ≤ w := by
    rw [← labels_image]
    exact (card_le_card (image_subset_image hP)).trans hy
  obtain ⟨Q,hq,hsize,_,hcost⟩ := tilted_bicycles _ _ P hy' (by linarith) hp he hR hs
  have hsub : labels Q ⊆ labels P := vertices_mono _ _ hq
  have hpair' := hpair.subset hq
  refine ⟨labels Q,hsub.trans hP,(card_le_card (image_subset_image hsub)).trans hcolors,?_,?_⟩
  · rwa [hpair'.count]
  · rw [labels_image Q y]
    exact (Nat.add_le_add_right (Nat.add_le_add_right hpair'.first_le _) _).trans hcost

private theorem tilted_supports (q : ℕ) (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (tail : C → Finset V)
    {v w k R ℓ s : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hsup : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ tail (c i))
    (ht : ∀ j ∈ E.image c, (tail j).card ≤ s)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 16*(R:ℝ) ≤ colorBound E.card v k)
    (hR : 100*(ℓ+1)*(2*s+q) ≤ R) (hs : 10*(ℓ+1) ≤ 2*s+q) :
    ∃ A ⊆ E, R < A.card ∧ (A.biUnion P).card + q ≤ R := by
  obtain ⟨A,ha,hcolors,hsize,hcost⟩ :=
    thin_endpoints_tilted E x y c hv hk hx hy hc hn hρ hpow hw hr hR hs
  have hsub : A.biUnion P ⊆ (A.image x ∪ A.image y) ∪ (A.image c).biUnion tail := by
    refine biUnion_subset.mpr fun i hi => (hsup i (ha hi)).trans (union_subset_union ?_ ?_)
    · exact insert_subset (mem_union_left _ (mem_image_of_mem x hi))
        (singleton_subset_iff.mpr (mem_union_right _ (mem_image_of_mem y hi)))
    · exact fun _ h => mem_biUnion.mpr ⟨c i,mem_image_of_mem _ hi,h⟩
  have hb : ((A.image c).biUnion tail).card ≤ 2*s :=
    (card_biUnion_le_card_mul _ _ s fun j hj => ht j (image_subset_image ha hj)).trans
      (Nat.mul_le_mul_right s hcolors)
  have hu := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add (card_union_le _ _) hb)
  exact ⟨A,ha,hsize,by omega⟩

/-- Two reservoirs, one per selected color, absorb all symbols after
the first two. Each reservoir is charged just once. -/
theorem thin_supports_tilted (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (tail : C → Finset V)
    {v w k R ℓ s : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hsup : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ tail (c i))
    (ht : ∀ j ∈ E.image c, (tail j).card ≤ s)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 16*(R:ℝ) ≤ colorBound E.card v k)
    (hR : 100*(ℓ+1)*(2*s) ≤ R) (hs : 10*(ℓ+1) ≤ 2*s) :
    ∃ A ⊆ E, R < A.card ∧ (A.biUnion P).card ≤ R :=
  tilted_supports 0 E x y c P tail hv hk hx hy hc hn hsup ht hρ hpow hw hr hR hs

/-- Leave one place free even after charging both reservoirs. -/
theorem thin_supports_tilted_extra (E : Finset ι) (x y : ι → V) (c : ι → C)
    (P : ι → Finset V) (tail : C → Finset V)
    {v w k R ℓ s : ℕ} {ρ : ℝ} (hv : 0 < v) (hk : 0 < k)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hc : (E.image c).card ≤ k) (hn : 4*v ≤ E.card)
    (hsup : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ tail (c i))
    (ht : ∀ j ∈ E.image c, (tail j).card ≤ s)
    (hρ : 2 ≤ ρ) (hpow : 2*(w:ℝ) < ρ^ℓ)
    (hw : 4*ρ*(w:ℝ) ≤ colorBound E.card v k)
    (hr : 16*(R:ℝ) ≤ colorBound E.card v k)
    (hR : 100*(ℓ+1)*(2*s+1) ≤ R) (hs : 10*(ℓ+1) ≤ 2*s+1) :
    ∃ A ⊆ E, R < A.card ∧ (A.biUnion P).card + 1 ≤ R :=
  tilted_supports 1 E x y c P tail hv hk hx hy hc hn hsup ht hρ hpow hw hr hR hs

end KiwiLean.P16a
