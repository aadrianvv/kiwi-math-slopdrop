module

public import KiwiLean.R420.Center

public section

/-! # Ordering the facets in both directions

The faces in the interval from the restriction R(s) to the facet s
are precisely those on which s is the highest incident facet. The
complementary restriction gives the analogous order from below.
In particular, each ridge has one facet on either side.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing
set_option autoImplicit false

variable {V : Type*} (Δ : Complex V) (d : ℕ)

abbrev Facet := {s : Finset V // Δ.face s ∧ s.card = d}

structure Shell [DecidableEq V] where
  height : Facet Δ d → ℝ
  R : Facet Δ d → Finset V
  sub : ∀ s, R s ⊆ s.val
  cover : ∀ t, Δ.face t → ∃ s, R s ⊆ t ∧ t ⊆ s.val
  back : ∀ t, Δ.face t → ∃ s, s.val \ R s ⊆ t ∧ t ⊆ s.val
  high : ∀ s t, R s ⊆ t.val → t ≠ s → height t < height s
  low : ∀ s t, s.val \ R s ⊆ t.val → t ≠ s → height s < height t

namespace Shell

variable [DecidableEq V] {Δ d} (S : Shell Δ d)
local notation "F" => Facet Δ d

@[expose] def C (s : F) := s.val \ S.R s

theorem subC (s : F) : S.C s ⊆ s.val := Finset.sdiff_subset

theorem dual (s : F) : (S.R s).card + (S.C s).card = d := by
  rw [C,Finset.card_sdiff_of_subset (S.sub s),Nat.add_sub_of_le
    (Finset.card_le_card (S.sub s)),s.property.2]


@[expose] def reverse : Shell Δ d where
  height s := -S.height s
  R := S.C
  sub := S.subC
  cover := S.back
  back := by
    intro t ft
    obtain ⟨s,a,b⟩ := S.cover t ft
    exact ⟨s,by rwa [C,Finset.sdiff_sdiff_eq_self (S.sub s)],b⟩
  high := fun s t a n => neg_lt_neg (S.low s t a n)
  low := by
    intro s t a n
    rw [C,Finset.sdiff_sdiff_eq_self (S.sub s)] at a
    exact neg_lt_neg (S.high s t a n)

theorem unique {s t : F} (hs : S.R s ⊆ t.val) (ht : S.R t ⊆ s.val) : s = t := by
  by_contra n
  exact (S.high _ _ hs (Ne.symm n)).not_ge (S.high _ _ ht n).le

theorem bottom : ∃ s, S.R s = s.val := by
  obtain ⟨s,hs,_⟩ := S.back ∅ Δ.empty
  exact ⟨s,Finset.Subset.antisymm (S.sub s) (Finset.sdiff_eq_empty_iff_subset.mp
    (Finset.Subset.antisymm hs (Finset.empty_subset _)))⟩

theorem ordered {s t : F} (h : Δ.face (S.R s ∪ S.C t)) (ne : s ≠ t) :
    S.height t < S.height s := by
  obtain ⟨u,_,hu⟩ := S.cover _ h
  obtain ⟨a,b⟩ := Finset.union_subset_iff.mp hu
  by_cases e : u = s
  · subst u; exact S.low _ _ b ne
  exact lt_of_le_of_lt (by
    rcases eq_or_ne u t with rfl|n
    · exact le_rfl
    exact (S.low _ _ b n).le) (S.high _ _ a e)

private theorem next (s : F) (x : V) (hx : x ∈ S.C s) :
    ∃ t : F, S.height t < S.height s ∧
      ∀ P : Finset V → Prop, Δ.ClosedAcross d P → P s.val → P t.val := by
  let r := s.val.erase x
  obtain ⟨xs,nx⟩ := Finset.mem_sdiff.mp hx
  have rs : r ⊆ s.val := Finset.erase_subset _ _
  have f := Δ.down rs s.property.1
  obtain ⟨t,a,b⟩ := S.back _ f
  have xt : x ∉ r := Finset.notMem_erase _ _
  have ne : t ≠ s := by rintro rfl; exact xt (a hx)
  have incl : S.R s ⊆ r := fun i hi => Finset.mem_erase.mpr
    ⟨fun e => nx (e ▸ hi),S.sub s hi⟩
  have size : r.card + 1 = d := by
    rw [Finset.card_erase_add_one xs,s.property.2]
  have rid (u : F) (hu : r ⊆ u.val) : u = s ∨ u = t := by
    by_cases h : S.R u ⊆ r
    · exact Or.inl (S.unique (h.trans rs) (incl.trans hu))
    right
    apply S.reverse.unique _ (a.trans hu)
    obtain ⟨z,hz,nz⟩ := Finset.not_subset.mp h
    have eq : insert z r = u.val := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨S.sub u hz,hu⟩)
      (by rw [Finset.card_insert_of_notMem nz,size,u.property.2])
    intro j hj
    obtain ⟨ju,nj⟩ := Finset.mem_sdiff.mp hj
    rw [← eq,Finset.mem_insert] at ju
    exact b (ju.resolve_left (by rintro rfl; exact nj hz))
  have card : r.card < t.val.card := by rw [t.property.2,← size]; omega
  obtain ⟨y,yt,yr⟩ := Finset.exists_mem_notMem_of_card_lt_card card
  have et : insert y r = t.val := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨yt,b⟩)
    (by rw [Finset.card_insert_of_notMem yr,size,t.property.2])
  have es : insert x r = s.val := Finset.insert_erase xs
  have xy : x ≠ y := by
    rintro rfl
    exact ne (Subtype.ext (et.symm.trans es))
  refine ⟨t,S.high _ _ (incl.trans b) ne,fun P closed hp => ?_⟩
  rw [← et]
  apply closed r f size x y xy _ (es.symm ▸ hp)
  intro z
  constructor
  · rintro ⟨zr,face⟩
    let u : F := ⟨insert z r,face,by rw [Finset.card_insert_of_notMem zr,size]⟩
    have mem : z ∈ u.val := Finset.mem_insert_self _ _
    rcases rid u (Finset.subset_insert _ _) with e|e
    · rw [e,← es,Finset.mem_insert] at mem
      exact Or.inl (mem.resolve_right zr)
    rw [e,← et,Finset.mem_insert] at mem
    exact Or.inr (mem.resolve_right zr)
  rintro (rfl|rfl)
  · exact ⟨xt,es.symm ▸ s.property.1⟩
  exact ⟨yr,et.symm ▸ t.property.1⟩

theorem top_unique {s t : F} (hs : S.R s = s.val) (ht : S.R t = t.val) : s = t := by
  apply S.reverse.unique
  · change s.val \ S.R s ⊆ t.val
    simp [hs]
  change t.val \ S.R t ⊆ s.val
  simp [ht]

variable [Fintype V]

theorem descend {P : Finset V → Prop} (closed : Δ.ClosedAcross d P)
    {s : F} (ps : P s.val) {t : F} (ht : S.R t = t.val) : P t.val := by
  classical
  let I := Finset.univ.filter fun u : F => P u.val
  obtain ⟨u,hu,low⟩ := Finset.exists_min_image I S.height
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ps⟩⟩
  have pu := (Finset.mem_filter.mp hu).2
  suffices S.R u = u.val from (S.top_unique this ht) ▸ pu
  apply Finset.Subset.antisymm (S.sub u)
  intro x hx
  by_contra nx
  obtain ⟨v,hv,step⟩ := S.next u x (Finset.mem_sdiff.mpr ⟨hx,nx⟩)
  exact hv.not_ge (low _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,step P closed pu⟩))

#print axioms descend
end Shell
end KiwiLean.R420
