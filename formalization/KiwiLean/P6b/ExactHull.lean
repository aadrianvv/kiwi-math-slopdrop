import KiwiLean.P6b.ExactUnion

/-! A comparison of the i-th member of one chain with the j-th from
the end of another forces its entire lower-left rectangle. A corner
using the full budget determines all cross comparisons. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

theorem failed_mono {s t i j u v : ℕ} (hi : i ≤ u) (hj : j ≤ v)
    (hu : u ≤ s) (hv : v ≤ t) : failed s t i j ⊆ failed s t u v := by
  intro X hx
  have hw := (mem_failed.mp hx).1
  have h₁ := (failed_suffix hw (hi.trans hu) (hj.trans hv)).mp hx
  have h₂ : X ∈ failed s t u j := by
    refine (failed_suffix hw hu (hj.trans hv)).mpr (lt_of_le_of_lt ?_ h₁)
    exact card_le_card (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (range_mono (by omega)))
  refine mem_failed.mpr ⟨hw,lt_of_le_of_lt ?_ (mem_failed.mp h₂).2⟩
  exact card_le_card (inter_subset_inter_left (range_mono (by omega)))

abbrev Demand (I : Type) := (I × I) × ℕ × ℕ

variable {I : Type} {a b c e : I} {m : I → ℕ} {D : Finset (Demand I)}
    {i j u v d : ℕ}

def rectangle (a b : I) (i j : ℕ) : Finset (Demand I) :=
  {(a,b)} ×ˢ ((Icc 1 i) ×ˢ (Icc 1 j))

theorem mem_rectangle :
    ((c,e),u,v) ∈ rectangle a b i j ↔ c = a ∧ e = b ∧ 1 ≤ u ∧ u ≤ i ∧ 1 ≤ v ∧ v ≤ j := by
  simp only [rectangle,mem_product,mem_singleton,Prod.mk.injEq,mem_Icc,and_assoc]

theorem card_rectangle (a b : I) (i j : ℕ) : (rectangle a b i j).card = i*j := by
  simp [rectangle,card_product,Nat.card_Icc]

structure ClosedDemands (m : I → ℕ) (D : Finset (Demand I)) : Prop where
  valid : ∀ a b i j, ((a,b),i,j) ∈ D →
    a ≠ b ∧ 1 ≤ i ∧ i ≤ m a ∧ 1 ≤ j ∧ j ≤ m b
  down : ∀ a b i j, ((a,b),i,j) ∈ D → rectangle a b i j ⊆ D

theorem ClosedDemands.exhaust (h : ClosedDemands m D) (hz : ((a,b),i,j) ∈ D)
    (hc : i*j = D.card) : D = rectangle a b i j :=
  (eq_of_subset_of_card_le (h.down a b i j hz)
    (by rw [card_rectangle,hc])).symm

variable [Fintype I] [DecidableEq I]

def rejected (X : Type) [Fintype X] [LinearOrder X] (m : I → ℕ) (D : Finset (Demand I)) :=
  D.biUnion fun z ↦ observed X m z.1.1 z.1.2 (failed (m z.1.1) (m z.1.2) z.2.1 z.2.2)

theorem rejected_rect (X : Type) [Fintype X] [LinearOrder X] (a b : I)
    (hi : 1 ≤ i) (hi' : i ≤ m a) (hj : 1 ≤ j) (hj' : j ≤ m b) :
    rejected X m (rectangle a b i j) = observed X m a b (failed (m a) (m b) i j) := by
  apply Finset.Subset.antisymm
  · apply biUnion_subset.mpr
    rintro ⟨⟨c,e⟩,u,v⟩ hz w hw
    obtain ⟨rfl,rfl,_,hu,_,hv⟩ := mem_rectangle.mp hz
    obtain ⟨h,h'⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨h,failed_mono hu hv hi' hj' h'⟩
  · intro w hw
    exact mem_biUnion.mpr ⟨((a,b),i,j),mem_rectangle.mpr ⟨rfl,rfl,hi,le_rfl,hj,le_rfl⟩,hw⟩

theorem first_rejected (X : Type) [Fintype X] [LinearOrder X] (hab : a ≠ b) (hd : 1 ≤ d)
    (ha : d ≤ m a) (hb : d ≤ m b) :
    ((rejected X m (rectangle a b 1 d)).card:ℝ) =
    (words X m).card * violation (m a) (m b) d := by
  rw [rejected_rect X a b le_rfl (hd.trans ha) hd hb,
    observed_weight X hab (show failed (m a) (m b) 1 d ⊆ shuffles (m a) (m b)
      from filter_subset _ _),violation_exact _ hd hb]

theorem last_rejected (X : Type) [Fintype X] [LinearOrder X] (hab : a ≠ b) (hd : 1 ≤ d)
    (ha : d ≤ m a) (hb : d ≤ m b) :
    ((rejected X m (rectangle a b d 1)).card:ℝ) =
    (words X m).card * violation (m b) (m a) d := by
  rw [rejected_rect X a b hd ha le_rfl (hd.trans hb),
    observed_weight X hab (show failed (m a) (m b) d 1 ⊆ shuffles (m a) (m b)
      from filter_subset _ _),failed_last hd ha (hd.trans hb),card_shuffles,violation,
    Nat.add_comm (m b) (m a),Nat.choose_symm_add (a := m a) (b := m b)]

theorem no_corner (X : Type) [Fintype X] [LinearOrder X] (h : ClosedDemands m D)
    (hc : D.card = d) (h₁ : ∀ a b, ((a,b),1,d) ∉ D) (h₂ : ∀ a b, ((a,b),d,1) ∉ D) :
    rejected X m D ⊆ minorUnion X m d := by
  apply biUnion_subset.mpr
  rintro ⟨⟨a,b⟩,i,j⟩ hz w hw
  obtain ⟨hab,hi,_,hj,_⟩ := h.valid a b i j hz
  have hij := card_le_card (h.down a b i j hz)
  rw [card_rectangle,hc] at hij
  have ha : i ≠ 1 ∨ j ≠ d := by
    by_contra! h'
    exact h₁ a b (by simpa only [h'.1,h'.2] using hz)
  have hb : j ≠ 1 ∨ i ≠ d := by
    by_contra! h'
    exact h₂ a b (by simpa only [h'.1,h'.2] using hz)
  obtain ⟨hw',hx⟩ := mem_filter.mp hw
  exact mem_biUnion.mpr ⟨(a,b),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hab⟩,
    mem_filter.mpr ⟨hw',minor_cover hi hj hij ha hb hx⟩⟩

#print axioms first_rejected
#print axioms last_rejected
#print axioms no_corner
end
end KiwiLean.P6b.Exact
