import KiwiLean.P6c.StructureExtract

/-! A finite-exception bound and a common isolated witness. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [PartialOrder V] [DecidableEq V]

/-- Endpoints of internal comparisons. -/
def touched (S : Finset V) :=
  (edges S).image Prod.fst ∪ (edges S).image Prod.snd

theorem touched_bound (S : Finset V) : (touched S).card ≤ 2*(edges S).card := by
  unfold touched
  rw [two_mul]
  exact (card_union_le _ _).trans (add_le_add card_image_le card_image_le)

variable [Fintype V]

/-- This includes the centers themselves, which are not self-adjacent. -/
def missing (C : Finset V) :=
  C.biUnion (fun x ↦ (nbr univ x)ᶜ)

/-- The common neighbors which are isolated in the induced leaf poset. -/
def good (C : Finset V) :=
  (missing C ∪ touched Cᶜ)ᶜ

theorem good_spec {C : Finset V} {y : V} (hy : y ∈ good C) :
    y ∈ Cᶜ ∧ (∀ x ∈ C, y ∈ nbr Cᶜ x) ∧ (∀ z ∈ Cᶜ, ¬ (y < z ∨ z < y)) := by
  have hn : y ∉ missing C ∪ touched Cᶜ := mem_compl.mp hy
  have h (x : V) (hx : x ∈ C) : y ∈ nbr univ x := by
    by_contra hb
    exact hn (mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_compl.mpr hb⟩))
  have hl : y ∈ Cᶜ := by
    apply mem_compl.mpr
    intro he
    simpa using (mem_nbr.mp (h y he)).2
  refine ⟨hl,fun x hx ↦ mem_nbr.mpr ⟨hl,(mem_nbr.mp (h x hx)).2⟩,?_⟩
  intro z hz hzy
  apply hn
  apply mem_union_right
  rcases hzy with hzy | hzy
  · exact mem_union_left _ (mem_image.mpr ⟨(y,z),mem_edges.mpr ⟨hl,hz,hzy⟩,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨(z,y),mem_edges.mpr ⟨hz,hl,hzy⟩,rfl⟩)

/-- Each missing vertex can be charged to one missing incidence. -/
theorem missing_bound (C : Finset V) :
    comparisonCount V + (missing C).card ≤ (edges Cᶜ).card + C.card*Fintype.card V := by
  induction C using Finset.induction_on with
  | empty => simp [missing,edges_univ]
  | @insert x C hx ih =>
    have hu : missing (insert x C) = (nbr univ x)ᶜ ∪ missing C := by
      simp [missing]
    have hset : Cᶜ \ {x} = (insert x C)ᶜ := by
      ext z
      simp [and_comm]
    have hd := edges_drop Cᶜ {x} (d := (nbr univ x).card) (by
      intro z hz
      rw [mem_singleton.mp hz]
      exact card_le_card (nbr_mono (subset_univ _) x))
    rw [hset,card_singleton,one_mul] at hd
    rw [hu,card_insert_of_notMem hx,Nat.succ_mul]
    have h₁ := card_union_le (nbr univ x)ᶜ (missing C)
    have h₂ := card_add_card_compl (nbr univ x)
    omega

/-- In particular, when m = r(n-r)+c, at most r²+3ℓ-c leaves
(or vertices, even counting centers) lie outside this common clean set. -/
theorem good_bound (C : Finset V) :
    comparisonCount V + (good C)ᶜ.card ≤ C.card*Fintype.card V + 3*(edges Cᶜ).card := by
  have h₁ := missing_bound C
  have h₂ := touched_bound Cᶜ
  have h₃ := card_union_le (missing C) (touched Cᶜ)
  unfold good
  rw [compl_compl]
  omega

theorem many_good (C : Finset V) (hc : 0 < C.card) :
    comparisonCount V ≤ (C.card-1)*Fintype.card V + 3*(edges Cᶜ).card + (good C).card := by
  have hh := good_bound C
  have hn := card_add_card_compl (good C)
  have he : C.card * Fintype.card V =
      (C.card-1)*Fintype.card V + Fintype.card V := by
    rw [← Nat.succ_mul, show (C.card-1).succ = C.card by omega]
  omega

/-- One isolated common neighbor orients every center simultaneously. -/
theorem orient {C : Finset V} (h : (good C).Nonempty) (x : V) (hx : x ∈ C) :
    (∀ y ∈ nbr Cᶜ x, x < y) ∨ (∀ y ∈ nbr Cᶜ x, y < x) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨_,hcommon,hiso⟩ := good_spec hz
  rcases (mem_nbr.mp (hcommon x hx)).2 with h | h
  · left
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_nbr.mp hy
    exact hxy.resolve_right (fun h' ↦ hiso y hy (Or.inr (h'.trans h)))
  · right
    intro y hy
    obtain ⟨hy,hxy⟩ := mem_nbr.mp hy
    exact hxy.resolve_left (fun h' ↦ hiso y hy (Or.inl (h.trans h')))

def width (r s K : ℕ) :=
  (2*r+1)*(r*(s^2+1)+2*K) + 2*((2*r+1)*s)*((2*r+1)*(s+1))

/-- The order-independent input needed for the two final regimes. -/
structure Core (r q K : ℕ) (C : Finset V) : Prop where
  size_eq : C.card = r
  large : ∀ x ∈ C, r*(q+1)+2*K ≤ (nbr univ x).card
  sparse : (edges Cᶜ).card ≤ 2*K*K
  common : q ≤ (good C).card
  aligned : ∀ x ∈ C, (∀ y ∈ nbr Cᶜ x, x < y) ∨ (∀ y ∈ nbr Cᶜ x, y < x)

theorem Core.leaf_degree {C : Finset V} {r q K : ℕ} (H : Core r q K C) {x : V}
    (hx : x ∈ C) : q ≤ (nbr Cᶜ x).card :=
  H.common.trans (card_le_card (fun _ hy ↦ (good_spec hy).2.1 x hx))

theorem extract (r s K : ℕ) (hr : 0 < r) (hK : 0 < K) (hs : K ≤ s)
    (hA : (Fintype.card V).factorial ≤ K*(s^2+1)^r * KiwiLean.P6a.extensions V)
    (hm : (r-1)*Fintype.card V + width r s K + 6*K*K + s^2 ≤ comparisonCount V) :
    ∃ C : Finset V, Core r (s^2) K C := by
  have hs' : 0 < s := hK.trans_le hs
  have hs2 : 0 < s^2 := by positivity
  have hcost : K*(s^2+1)^r < (s+1)^(2*r+1) := by
    rw [pow_succ' (s+1) (2*r),pow_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (show s^2+1 ≤ (s+1)^2 by nlinarith) r))
      (Nat.mul_lt_mul_of_pos_right (show K < s+1 by omega) (by positivity))
  obtain ⟨C,hc,hdeg⟩ := high_centers r (2*r+1) s (r*(s^2+1)+2*K) _ hA hcost (by
    unfold width at hm
    omega)
  have hlim : K*(s^2+1)^r < (s^2+1)^C.card * (K+1) := by
    rw [hc,mul_comm K]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (by positivity)
  have hleaf := leaf_bound C (s^2) K _ hK hA hlim (by rw [hc]; exact hdeg)
  have hgood : s^2 ≤ (good C).card := by
    have hh := many_good C (hc.symm ▸ hr)
    rw [hc] at hh
    have he : 6*K*K = 3*(2*K*K) := by ring
    rw [he] at hm
    omega
  exact ⟨C,hc,hdeg,hleaf,hgood,orient (card_pos.mp (hs2.trans_le hgood))⟩

#print axioms good_bound
#print axioms extract

end
end KiwiLean.P6c.Structure
