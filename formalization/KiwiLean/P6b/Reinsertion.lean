import KiwiLean.P6b.Transversal

/-! P6b §3: deterministic fiber constraints from high common neighbors.
The embedding may be the inclusion after deleting one vertex or two. -/
namespace KiwiLean.P6b
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

variable {V W I : Type} [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]

/-- A clique reinserted into the base graph and a transversal inside
its common neighborhood must together fit the simplex constraint. -/
theorem linked_thresholds (G : SimpleGraph V) (e : W ↪ V)
    (c : W → I) (S : Finset I) (A : I → Finset W) (R : Finset V)
    (hR : G.IsClique (↑R : Set V))
    (hcol : ∀ i ∈ S, ∀ w ∈ A i, c w = i)
    (hlink : ∀ i ∈ S, ∀ w ∈ A i, ∀ u ∈ R, G.Adj u (e w))
    (hsize : ∀ i ∈ S, S.card * editRadius (G.comap e) c < (A i).card)
    (x : V → ℝ) (z : I → ℝ) (hx : Feasible G x)
    (hz : ∀ i ∈ S, ∀ w ∈ A i, z i ≤ x (e w)) :
    (∑ u ∈ R, x u) + (∑ i ∈ S, z i) ≤ 1 := by
  obtain ⟨f,hf,hcl⟩ := transversal_of_edits (G.comap e) c S A hcol hsize
  let g (i : I) := e (f i)
  have hi : Set.InjOn g (↑S : Set I) := by
    intro i hi j hj he
    have hh := congrArg c (e.injective he)
    exact (hcol i hi _ (hf i hi)).symm.trans (hh.trans (hcol j hj _ (hf j hj)))
  have hl (u : V) (hu : u ∈ R) (v : V) (hv : v ∈ S.image g) : G.Adj u v := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact hlink i hi _ (hf i hi) u hu
  have hd : Disjoint R (S.image g) :=
    Finset.disjoint_left.mpr (fun u hu hv ↦ (hl u hu u hv).ne rfl)
  have hc : G.IsClique (↑(R ∪ S.image g) : Set V) := by
    intro u hu v hv hne
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact hR hu hv hne
    · exact hl u hu v hv
    · exact (hl v hv u hu).symm
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact hcl (mem_image_of_mem f hi) (mem_image_of_mem f hj)
        (fun h ↦ hne (congrArg e h))
  have hh := hx _ hc
  rw [sum_union hd,sum_image hi] at hh
  exact (add_le_add le_rfl (sum_le_sum (fun i hi ↦ hz i hi _ (hf i hi)))).trans hh

/-- Only the parts outside J need to supply high common neighbors.
The same inequality applies to fibers over a single vertex and an edge. -/
theorem reinsert_bound [Fintype I] [DecidableEq I] (G : SimpleGraph V) (e : W ↪ V)
    (c : W → I) (J : Finset I) (A : I → Finset W) (R : Finset V)
    (hR : G.IsClique (↑R : Set V))
    (hcol : ∀ i ∉ J, ∀ w ∈ A i, c w = i)
    (hlink : ∀ i ∉ J, ∀ w ∈ A i, ∀ u ∈ R, G.Adj u (e w))
    (x : V → ℝ) (v : I → ℝ) (ε : ℝ) (hx : Feasible G x) (hv : ∑ i, v i = 1)
    (Q : ℕ) (hQ : Fintype.card I * editRadius (G.comap e) c ≤ Q)
    (hhigh : ∀ i ∉ J, Q < ((A i).filter (fun w ↦ v i - ε ≤ x (e w))).card) :
    (∑ u ∈ R, x u) ≤ (∑ i ∈ J, v i) + ((Fintype.card I - J.card : ℕ):ℝ)*ε := by
  let S := (univ : Finset I) \ J
  let B (i : I) := (A i).filter (fun w ↦ v i - ε ≤ x (e w))
  have hn (i : I) (hi : i ∈ S) : i ∉ J := (mem_sdiff.mp hi).2
  have hs : S.card * editRadius (G.comap e) c ≤ Q :=
    (Nat.mul_le_mul_right _ (card_le_univ _)).trans hQ
  have hh := linked_thresholds G e c S B R hR
    (fun i hi w hw ↦ hcol i (hn _ hi) w (mem_filter.mp hw).1)
    (fun i hi w hw ↦ hlink i (hn _ hi) w (mem_filter.mp hw).1)
    (fun i hi ↦ hs.trans_lt (hhigh i (hn _ hi))) x (fun i ↦ v i - ε) hx
    (fun _ _ _ hw ↦ (mem_filter.mp hw).2)
  have ht : (∑ i ∈ S, v i) + (∑ i ∈ J, v i) = 1 :=
    (Finset.sum_sdiff (f := v) (subset_univ J)).trans hv
  have hs' : S.card = Fintype.card I - J.card :=
    (card_sdiff_of_subset (subset_univ J)).trans (by rw [card_univ])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,hs'] at hh
  linarith only [hh,ht]

#print axioms linked_thresholds
#print axioms reinsert_bound
end
end KiwiLean.P6b
