import KiwiLean.P5d.HighWindow

/-! The empty-gap case has only B choices: extend the charged run
to a full comparison window. This saves an entire power of B. -/
namespace KiwiLean.P5d.High
open Finset
open scoped Classical
noncomputable section

def boxes (B : ℕ) := range B ×ˢ range B

def groups (B L r : ℕ) := ((boxes B).powersetCard r).filter (Jumps L (range B))

def Safe (A : ℕ) (g : Finset Span) (w : Span) :=
  w.1 ≤ w.2 ∧ w.2 < w.1+A ∧ ∀ p ∈ g, p.2 ≤ w.1 ∨ w.2 ≤ p.1

def windows (A B : ℕ) (g : Finset Span) : Finset Span :=
  if g = ∅ then (range B).image (fun i ↦ (i,i+A-1))
  else (boxes B).filter (Safe A g)

def abnormal (B L M : ℕ) (R : ℝ) : Set (ℕ → VectorD d) :=
  (regularEvent B M R)ᶜ ∪ ⋃ g ∈ groups B L d, gaps M R g

variable {d n M L B A r : ℕ} {R : ℝ} {w : Span} {s : Finset ℕ}
    {x : ℕ → VectorD d} {g : Finset Span}

theorem groups_iff : g ∈ groups B L r ↔ g.card = r ∧ Jumps L (range B) g := by
  rw [groups,mem_filter,mem_powersetCard]
  exact ⟨fun h ↦ ⟨h.1.2,h.2⟩,fun h ↦
    ⟨⟨fun p hp ↦ mem_product.mpr (h.2.ends _ hp),h.1⟩,h.2⟩⟩

theorem windows_safe (hA : 0 < A) (hw : w ∈ windows A B g) : Safe A g w := by
  by_cases hg : g = ∅
  · rw [windows,ite_eq_left hg] at hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    refine ⟨by change i ≤ i+A-1; omega,by change i+A-1 < i+A; omega,?_⟩
    simp [hg]
  · rw [windows,ite_eq_right hg] at hw
    exact (mem_filter.mp hw).2

theorem groups_card (B L r : ℕ) : (groups B L r).card ≤ (B^2)^r := by
  unfold groups
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard,boxes,card_product,card_range,← sq]
  exact Nat.choose_le_pow _ _

theorem windows_card (hB : 0 < B) (A : ℕ) (g : Finset Span) :
    (windows A B g).card ≤ B*B^g.card := by
  by_cases hg : g = ∅
  · rw [windows,ite_eq_left hg,hg,card_empty,pow_zero,mul_one]
    exact card_image_le.trans_eq (card_range _)
  · rw [windows,ite_eq_right hg]
    refine (card_filter_le _ _).trans ?_
    rw [boxes,card_product,card_range]
    exact Nat.mul_le_mul_left _ (le_self_pow₀ hB (card_pos.mpr
      (nonempty_iff_ne_empty.mpr hg)).ne')

theorem small_jumps (hM : 0 < M) (hs : s ⊆ range (B*M))
    (hc : Chain (· ≤ ·) (walk x) s) (hx : x ∉ abnormal B L M R)
    (hg : Jumps L (parents M s) g) : g.card < d := by
  by_contra! h
  obtain ⟨t,ht,he⟩ := Finset.exists_subset_card_eq h
  have hh : Jumps L (range B) t := by
    refine ⟨fun p hp ↦ ?_,fun p hp ↦ hg.large p (ht hp),
      fun p hp q hq ↦ hg.separate p (ht hp) q (ht hq)⟩
    have ha := hg.ends p (ht hp)
    exact ⟨parents_subset hM hs ha.1,parents_subset hM hs ha.2⟩
  have hr : x ∈ regularEvent B M R := by
    by_contra hh'
    exact hx (Or.inl hh')
  apply hx
  refine Or.inr (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr
    ⟨groups_iff.mpr ⟨he,hh⟩,mem_gaps.mpr ?_⟩⟩)
  intro p hp
  have ha := hg.ends p (ht hp)
  exact forced_gap hM hs hc hr ha.1 ha.2 (lt_of_le_of_lt (Nat.le_add_right _ _)
    (hg.large p (ht hp)))

theorem cover (hB : 0 < B) (hM : 0 < M) (hA : d*(2*L+1) ≤ A)
    (hx : x ∉ abnormal B L M R) :
    ∃ r ∈ range d, ∃ g ∈ groups B L r, ∃ w ∈ windows A B g,
      x ∈ gaps M R g ∧ weakLis (B*M) x ≤ (r+1)*window M w x := by
  have hr : x ∈ regularEvent B M R := by
    by_contra hh
    exact hx (Or.inl hh)
  obtain ⟨s,hs,hc,he⟩ := chain_attained (· ≤ ·) (B*M) (walk x)
  have hn : s.Nonempty := card_pos.mp
    ((strict_nonempty (Nat.mul_pos hB hM) x).trans_le ((strict_le_weak _ _).trans_eq he.symm))
  have hk := fun g ↦ small_jumps (g := g) hM hs hc hx
  obtain ⟨g,u,v,t,hg,hu,hv,huv,ha,hout,ht,hb,htc⟩ := charge hn hA hk
  have hh := parents_subset hM hs
  have hgr : Jumps L (range B) g :=
    ⟨fun p hp ↦ ⟨hh (hg.ends p hp).1,hh (hg.ends p hp).2⟩,hg.large,hg.separate⟩
  have hgap : x ∈ gaps M R g := mem_gaps.mpr (fun p hp ↦
    forced_gap hM hs hc hr (hg.ends p hp).1 (hg.ends p hp).2
      (lt_of_le_of_lt (Nat.le_add_right _ _) (hg.large p hp)))
  have ht' : Chain (· ≤ ·) (walk x) t :=
    fun i hi j hj ↦ hc i (ht hi) j (ht hj)
  refine ⟨g.card,mem_range.mpr (hk g hg),g,groups_iff.mpr ⟨rfl,hgr⟩,?_⟩
  have hw : ∃ w ∈ windows A B g, t.card ≤ window M w x := by
    by_cases h : g = ∅
    · rw [windows,ite_eq_left h]
      refine ⟨(u,u+A-1),mem_image.mpr ⟨u,hh hu,rfl⟩,
        in_window hM (by change u ≤ u+A-1; omega) ht' ?_⟩
      intro i hi
      exact ⟨(hb _ hi).1,(hb _ hi).2.trans (by change v ≤ u+A-1; omega)⟩
    · rw [windows,ite_eq_right h]
      exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hh hu,hh hv⟩,huv,ha,hout⟩,
        in_window hM huv ht' hb⟩
  obtain ⟨w,hw,hc'⟩ := hw
  exact ⟨w,hw,hgap,he.symm.trans_le (htc.trans (Nat.mul_le_mul_left _ hc'))⟩

#print axioms cover
end
end KiwiLean.P5d.High
