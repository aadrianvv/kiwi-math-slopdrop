module

public import KiwiLean.P16a.BicycleTree

/-! Local alternatives for packing excess in a graph with one-vertex
terminals. Each label is represented by its set of incident vertices. -/
@[expose] public section
namespace KiwiLean.P16a.TerminalPack
open Finset

variable {E V : Type} [DecidableEq E] [DecidableEq V]

def Valid (p : E → Finset V) (A : Finset E) : Prop :=
  ∀ e ∈ A, (p e).card = 1 ∨ (p e).card = 2

def Sparse (p : E → Finset V) (A : Finset E) : Prop :=
  ∀ O ⊆ A, (∀ e ∈ O, (p e).card ≠ 1) → O.card ≤ (O.biUnion p).card

def Good (p : E → Finset V) (B : Finset E) : Prop :=
  (B.biUnion p).card < B.card ∧ (B.filter fun e => (p e).card = 1).card ≤ 2

def Packed (p : E → Finset V) (A : Finset E) : Prop :=
  ∃ C : Finset (Finset E), (C : Set (Finset E)).PairwiseDisjoint id ∧
    (∀ B ∈ C, B ⊆ A ∧ Good p B) ∧ A.card ≤ (A.biUnion p).card + 3*C.card

variable {A : Finset E} {p : E → Finset V}

lemma terminals_disjoint (hs : ¬∃ B ⊆ A, B.card ≤ 3 ∧ Good p B) :
    ((A.filter fun e => (p e).card = 1) : Set E).PairwiseDisjoint p := by
  intro e he f hf hne
  obtain ⟨he, he'⟩ := mem_filter.mp he
  obtain ⟨hf, hf'⟩ := mem_filter.mp hf
  obtain ⟨x,hx⟩ := card_eq_one.mp he'
  obtain ⟨y,hy⟩ := card_eq_one.mp hf'
  change Disjoint (p e) (p f)
  rw [hx,hy, disjoint_singleton]
  rintro rfl
  have hh : ({e,f} : Finset E).card = 2 := card_pair hne
  refine hs ⟨{e,f}, by simp [insert_subset_iff,he,hf], by omega, ?_, (card_filter_le _ _).trans hh.le⟩
  rw [hh]
  simp [hx,hy]

omit [DecidableEq E] in
private lemma incidence_sum (p : E → Finset V) (A : Finset E) :
    (∑ v ∈ A.biUnion p, #{e ∈ A | v ∈ p e}) = ∑ e ∈ A, (p e).card := by
  rw [show (∑ v ∈ A.biUnion p, #{e ∈ A | v ∈ p e}) =
      ∑ v ∈ A.biUnion p, ∑ e ∈ A, if v ∈ p e then 1 else (0:ℕ) by simp]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [sum_boole, Nat.cast_id]
  exact congrArg card (by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,h⟩,h⟩⟩)

/-- Unless two terminal edges are at distance at most one, a vertex
incident to at most two labels is available for elimination. -/
lemma low_degree (hp : Valid p A) (ho : Sparse p A) (hne : A.Nonempty)
    (hs : ¬∃ B ⊆ A, B.card ≤ 3 ∧ Good p B) :
    ∃ v ∈ A.biUnion p, #{e ∈ A | v ∈ p e} ≤ 2 := by
  by_contra! h
  let T := A.filter fun e => (p e).card = 1
  let O := A.filter fun e => (p e).card ≠ 1
  let S := A.biUnion p
  have ht (e : E) (he : e ∈ T) := (mem_filter.mp he).2
  have ht' : (T.biUnion p).card = T.card := by
    rw [card_biUnion (terminals_disjoint hs)]
    rw [sum_congr (s₂ := T) rfl (g := fun _ => 1) ht]; simp
  have hts : T.biUnion p ⊆ S := biUnion_subset_biUnion_of_subset_left p (filter_subset _ _)
  have hc : O.card ≤ S.card :=
    (ho O (filter_subset _ _) (fun _ he => (mem_filter.mp he).2)).trans
      (card_le_card (biUnion_subset_biUnion_of_subset_left p (filter_subset _ _)))
  have ht₀ := card_le_card hts
  have hc' : 3*S.card ≤ T.card + 2*O.card := by
    have := sum_le_sum (s := S) (f := fun _ => 3)
      (g := fun v => #{e ∈ A | v ∈ p e}) (fun v hv => h v hv)
    rw [incidence_sum, ← sum_filter_add_sum_filter_not A (fun e => (p e).card = 1)] at this
    have ht₁ : ∑ e ∈ T, (p e).card = T.card := by rw [← card_biUnion (terminals_disjoint hs),ht']
    have ho₁ : ∑ e ∈ O, (p e).card ≤ O.card * 2 :=
      sum_le_card_nsmul _ _ _ (fun e he => by
        rcases hp e (mem_filter.mp he).1 with h|h <;> omega)
    change ∑ _v ∈ S, 3 ≤ (∑ e ∈ T, (p e).card) + ∑ e ∈ O, (p e).card at this
    rw [sum_const, smul_eq_mul, ht₁] at this
    omega
  have htS : T.biUnion p = S := eq_of_subset_of_card_le hts (by omega)
  have hn : O.Nonempty := by
    have ha := card_pos.mpr hne
    have hu : T.card + O.card = A.card := card_filter_add_card_filter_not _
    exact card_pos.mp (by omega)
  obtain ⟨e,he⟩ := hn
  obtain ⟨he,h₂⟩ := mem_filter.mp he
  obtain ⟨x,y,hxy,he'⟩ := card_eq_two.mp ((hp e he).resolve_left h₂)
  have htV (v : V) (hv : v ∈ p e) : ∃ f ∈ A, f ≠ e ∧ p f = {v} := by
    have hv' : v ∈ S := mem_biUnion.mpr ⟨e,he,hv⟩
    rw [← htS] at hv'
    obtain ⟨f,hf,hfv⟩ := mem_biUnion.mp hv'
    obtain ⟨z,hz⟩ := card_eq_one.mp (ht f hf)
    rw [hz,mem_singleton] at hfv
    exact ⟨f,(mem_filter.mp hf).1,fun h => h₂ (h ▸ ht f hf), hfv.symm ▸ hz⟩
  obtain ⟨f,hf,hfe,hf'⟩ := htV x (by simp [he'])
  obtain ⟨g,hg,hge,hg'⟩ := htV y (by simp [he'])
  have hfg : f ≠ g := by rintro rfl; rw [hf'] at hg'; exact hxy (singleton_injective hg')
  have h₃ : ({e,f,g} : Finset E).card = 3 := by
    rw [card_insert_of_notMem (by simp [Ne.symm hfe,Ne.symm hge]), card_pair hfg]
  refine hs ⟨{e,f,g}, by simp [insert_subset_iff,he,hf,hg], h₃.le, ?_, ?_⟩
  · rw [h₃]
    simp [he',hf',hg',card_pair hxy]
  · have hsub : ({e,f,g} : Finset E).filter (fun i => (p i).card = 1) ⊆ {f,g} := by
      intro i hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact (mem_insert.mp hi).resolve_left (fun h => h₂ (h ▸ hi'))
    exact (card_le_card hsub).trans (card_pair hfg).le

end KiwiLean.P16a.TerminalPack
