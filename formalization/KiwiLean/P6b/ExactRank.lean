import KiwiLean.P6b.ExactWords

/-! The prefix test in a two-letter projection is exactly a failed
comparison between the corresponding positions of the full word. -/
namespace KiwiLean.P6b.Exact
open Finset
noncomputable section

section Rank
variable {X : Type} [LinearOrder X] {P A : Finset X} {x y : X}

theorem before_comparison (hy : y ∈ P) :
    before P y < before P x ↔ y < x := by
  constructor
  · intro h
    by_contra! h'
    have hle : P.filter (· < x) ⊆ P.filter (· < y) := fun _ hz ↦
      mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans_le h'⟩
    exact h.not_ge (card_le_card hle)
  · intro h
    apply card_lt_card
    refine ⟨fun _ hz ↦ mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.trans h⟩,
      fun h' ↦ ?_⟩
    exact lt_irrefl y (mem_filter.mp (h' (mem_filter.mpr ⟨hy,h⟩))).2

theorem before_image_rank (hA : A ⊆ P) (x : X) :
    before (A.image (before P)) (before P x) = before A x := by
  have he : (A.image (before P)).filter (· < before P x) =
      (A.filter (· < x)).image (before P) := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,h'⟩ := mem_filter.mp hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,(before_comparison (hA hy)).mp h'⟩)
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨h,h'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ h,(before_comparison (hA h)).mpr h'⟩
  have hi : Set.InjOn (before P) (↑(A.filter (· < x)) : Set X) := by
    intro u hu v hv
    exact (before_strict P).injOn (hA (mem_filter.mp hu).1) (hA (mem_filter.mp hv).1)
  exact (congrArg Finset.card he).trans (card_image_of_injOn hi)

theorem prefix_rank {S : Finset ℕ} {a : ℕ} (ha : a ∈ S) (L : ℕ) :
    (S ∩ range L).card < before S a + 1 ↔ L ≤ a := by
  constructor
  · intro h
    by_contra! h'
    have hs : S.filter (· < a) ⊂ S ∩ range L := by
      refine ⟨?_,fun h₀ ↦ lt_irrefl a (mem_filter.mp
        (h₀ (mem_inter.mpr ⟨ha,mem_range.mpr h'⟩))).2⟩
      intro y hy
      obtain ⟨hs,ha'⟩ := mem_filter.mp hy
      exact mem_inter.mpr ⟨hs,mem_range.mpr (ha'.trans h')⟩
    exact (Nat.le_of_lt_succ h).not_gt (card_lt_card hs)
  · intro h
    apply Nat.lt_succ_of_le
    apply card_le_card
    intro y hy
    obtain ⟨hs,hL⟩ := mem_inter.mp hy
    exact mem_filter.mpr ⟨hs,(mem_range.mp hL).trans_le h⟩

end Rank

variable {X I : Type} [Fintype X] [LinearOrder X] [Fintype I] [DecidableEq I]
  {m : I → ℕ} {a b : I} {w : X → I}

omit [Fintype I] in
theorem before_joint (hab : a ≠ b) (w : X → I) (x : X) :
    before (joint w a b) x = before (letter w a) x + before (letter w b) x := by
  rw [before,joint,filter_union]
  apply card_union_of_disjoint
  refine disjoint_left.mpr fun _ h h' ↦ ?_
  exact hab ((mem_letter.mp (mem_filter.mp h).1).symm.trans
    (mem_letter.mp (mem_filter.mp h').1))

theorem before_sorted (hw : w ∈ words X m) (a : I) (i : Fin (m a)) :
    before (letter w a) (sorted hw ⟨a,i⟩) = i.val := by
  let f (z : Fin (m a)) := sorted hw ⟨a,z⟩
  have hmono : StrictMono f := sorted_strict hw a
  have hr : Set.range f = (letter w a : Set X) :=
    (letter w a).range_orderEmbOfFin (mem_words.mp hw a)
  have he : (letter w a).filter (· < f i) = (Iio i).image f := by
    ext x
    constructor
    · intro hx
      obtain ⟨hh,h'⟩ := mem_filter.mp hx
      obtain ⟨z,rfl⟩ := (show x ∈ Set.range f by rw [hr]; exact hh)
      exact mem_image_of_mem f (mem_Iio.mpr (hmono.lt_iff_lt.mp h'))
    · intro hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact mem_filter.mpr ⟨mem_letter.mpr (letter_sorted hw a z),hmono (mem_Iio.mp hz)⟩
  change ((letter w a).filter (· < f i)).card = i.val
  rw [he,card_image_of_injective _ hmono.injective,Fin.card_Iio]

theorem projected_violation (hw : w ∈ words X m) (hab : a ≠ b)
    (i : Fin (m a)) (j : Fin (m b)) :
    projection w a b ∈ failed (m a) (m b) (i.val+1) (m b-j.val) ↔
      sorted hw ⟨b,j⟩ < sorted hw ⟨a,i⟩ := by
  let x := sorted hw ⟨a,i⟩
  let y := sorted hw ⟨b,j⟩
  have hx : x ∈ letter w a := mem_letter.mpr (letter_sorted hw a i)
  have hy : y ∈ letter w b := mem_letter.mpr (letter_sorted hw b j)
  have h₁ := prefix_rank (mem_image_of_mem (before (joint w a b)) hx) (j.val+(i.val+1))
  have hs : letter w a ⊆ joint w a b := subset_union_left
  rw [before_image_rank hs] at h₁
  unfold x at h₁
  rw [before_sorted hw] at h₁
  rw [mem_failed,and_iff_right (proj_word hab hw),Nat.sub_sub_self j.isLt.le]
  refine h₁.trans ?_
  have hc := before_comparison (x := x) hy
  unfold x y at hc
  rw [before_sorted hw] at hc
  rw [before_joint hab,before_sorted hw,← hc]
  omega

#print axioms projected_violation
end
end KiwiLean.P6b.Exact
