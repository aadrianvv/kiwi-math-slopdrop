import KiwiLean.P6c.StructurePack

/-! Extract large-degree centers and suppress all but constantly many
leaf comparisons, using only an explicit extension-count lower bound. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

private theorem lin_pow (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    omega

variable {V : Type} [PartialOrder V]

theorem HasPack.weaken {R : Finset V} {u w : ℕ} (h : HasPack R w) (hle : u ≤ w) :
    HasPack R u := by
  obtain ⟨L,hL,hsub,hprod⟩ := h
  exact ⟨L,hL,hsub,hle.trans hprod⟩

/-- Either a K-edge star or a K-edge matching. -/
theorem witness (S : Finset V) (K : ℕ) (hK : 0 < K)
    (hE : 2*K*K < (edges S).card) :
    ∃ R ⊆ S, R.card ≤ 2*K ∧ HasPack R (K+1) := by
  by_cases h : ∃ x ∈ S, K ≤ (nbr S x).card
  · obtain ⟨x,hx,hx'⟩ := h
    obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hx'
    have hpack := addStar emptyPack hT (disjoint_empty_right _)
    rw [union_empty,ht,mul_one] at hpack
    refine ⟨insert x T,?_,?_,hpack⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hx
      · exact (mem_nbr.mp (hT hz)).1
    · have h' := card_insert_le x T
      omega
  · have hd : ∀ x ∈ S, (nbr S x).card ≤ K := by
      intro x hx
      exact le_of_not_ge (fun h' ↦ h ⟨x,hx,h'⟩)
    obtain ⟨R,hR,hr,hpack⟩ := matching S K K hd hE
    exact ⟨R,hR,hr,hpack.weaken (lin_pow K)⟩

variable [DecidableEq V] [Fintype V]

private theorem charge_le {A w : ℕ}
    (hA : (Fintype.card V).factorial ≤ A * KiwiLean.P6a.extensions V)
    (hw : w * KiwiLean.P6a.extensions V ≤ (Fintype.card V).factorial) : w ≤ A := by
  have hp : 0 < KiwiLean.P6a.extensions V := by
    by_contra! h
    have hz : KiwiLean.P6a.extensions V = 0 := by omega
    rw [hz,mul_zero] at hA
    exact (Nat.factorial_pos _).not_ge hA
  exact le_of_mul_le_mul_right (hw.trans hA) hp

/-- Fewer than p high-degree vertices can be present at this threshold. -/
theorem few_high (p s A : ℕ)
    (hA : (Fintype.card V).factorial ≤ A * KiwiLean.P6a.extensions V)
    (hcost : A < (s+1)^p) :
    (univ.filter (fun x : V ↦ p*(s+1) ≤ (nbr univ x).card)).card < p := by
  by_contra! h
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq h
  have hlim := centers_bound C ∅ s 1 emptyPack (disjoint_empty_right _) (by
    intro x hx
    rw [hc,card_empty,add_zero]
    exact (mem_filter.mp (hC hx)).2)
  rw [hc,mul_one] at hlim
  exact hcost.not_ge (charge_le hA hlim)

/-- Removing the high vertices leaves boundedly many edges at scale s².
No exponential-vs-polynomial limit is needed: 2^(ps) ≥ (s+1)^p. -/
theorem residual_bound (S : Finset V) (p s A : ℕ)
    (hA : (Fintype.card V).factorial ≤ A * KiwiLean.P6a.extensions V)
    (hcost : A < (s+1)^p)
    (hdeg : ∀ x ∈ S, (nbr S x).card ≤ p*(s+1)) :
    (edges S).card ≤ 2*(p*s)*(p*(s+1)) := by
  by_contra! h
  obtain ⟨R,_,_,hp⟩ := matching S (p*s) (p*(s+1)) hdeg h
  obtain ⟨L,hL,_,hprod⟩ := hp
  have hh := charge_le hA ((Nat.mul_le_mul_right _ hprod).trans (poset_star_pack_bound L hL))
  rw [mul_comm p s,pow_mul] at hh
  exact hcost.not_ge ((Nat.pow_le_pow_left (lin_pow s) p).trans hh)

/-- A finite averaging argument, for an arbitrary desired degree D.
The parameters may be set to p = 2r+1 and s of order sqrt(n). -/
theorem high_centers (r p s D A : ℕ)
    (hA : (Fintype.card V).factorial ≤ A * KiwiLean.P6a.extensions V)
    (hcost : A < (s+1)^p)
    (hm : (r-1)*Fintype.card V + p*D + 2*(p*s)*(p*(s+1)) < comparisonCount V) :
    ∃ C : Finset V, C.card = r ∧ ∀ x ∈ C, D ≤ (nbr univ x).card := by
  let H := univ.filter (fun x : V ↦ p*(s+1) ≤ (nbr univ x).card)
  let J := H.filter (fun x ↦ D ≤ (nbr univ x).card)
  have hc : H.card < p := few_high p s A hA hcost
  have hJ : J ⊆ H := filter_subset _ _
  have hres : (edges (univ \ H)).card ≤ 2*(p*s)*(p*(s+1)) := by
    apply residual_bound _ p s A hA hcost
    intro x hx
    apply (card_le_card (nbr_mono (subset_univ _) x)).trans
    exact le_of_not_ge (fun h ↦ (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hr : r ≤ J.card := by
    by_contra! hh
    have h₁ := edges_drop univ J (d := Fintype.card V) (fun x _ ↦ card_le_univ _)
    rw [edges_univ] at h₁
    have h₂ := edges_drop (univ \ J) (H \ J) (d := D) (by
      intro x hx
      apply (card_le_card (nbr_mono (subset_univ _) x)).trans
      exact le_of_not_ge (fun h ↦ (mem_sdiff.mp hx).2
        (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))
    have eq : (univ \ J) \ (H \ J) = univ \ H := by
      ext x
      simp only [mem_sdiff,mem_univ,true_and]
      constructor
      · exact fun ⟨hu,hv⟩ hx ↦ hv ⟨hx,hu⟩
      · exact fun hx ↦ ⟨fun h ↦ hx (hJ h),fun h ↦ hx h.1⟩
    rw [eq] at h₂
    have h₃ := Nat.mul_le_mul_right (Fintype.card V) (show J.card ≤ r-1 by omega)
    have h₄ := Nat.mul_le_mul_right D ((card_le_card (show H \ J ⊆ H from sdiff_subset)).trans hc.le)
    omega
  obtain ⟨C,hC,hc'⟩ := exists_subset_card_eq hr
  exact ⟨C,hc',fun _ hx ↦ (mem_filter.mp (hC hx)).2⟩

/-- Reserve the endpoints of the leaf witness *before* selecting center
stars. This replaces the probabilistic splitting step in the paper. -/
theorem leaf_bound (C : Finset V) (k K A : ℕ) (hK : 0 < K)
    (hA : (Fintype.card V).factorial ≤ A * KiwiLean.P6a.extensions V)
    (hcost : A < (k+1)^C.card * (K+1))
    (hdeg : ∀ x ∈ C, C.card*(k+1)+2*K ≤ (nbr univ x).card) :
    (edges Cᶜ).card ≤ 2*K*K := by
  by_contra! h
  obtain ⟨R,hR,hr,hpack⟩ := witness Cᶜ K hK h
  have hdis : Disjoint C R := disjoint_left.mpr
    (fun _ hx hx' ↦ mem_compl.mp (hR hx') hx)
  have hh := centers_bound C R k (K+1) hpack hdis (fun x hx ↦
    (add_le_add le_rfl hr).trans (hdeg x hx))
  exact hcost.not_ge (charge_le hA hh)

#print axioms high_centers
#print axioms leaf_bound

end
end KiwiLean.P6c.Structure
