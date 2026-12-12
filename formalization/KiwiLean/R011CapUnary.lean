import KiwiLean.R011Chart
import KiwiLean.R011GreedyExposure

namespace KiwiLean.R011.Cap
open Finset
variable {α : Type} [DecidableEq α] {s I J : Finset α} {A : Finset (Finset α)}
    {w : α → α → ℝ} {b : α → ℝ} {i j : α}

def proj (A : Finset (Finset α)) (J : Finset α) := A.image (fun a => a ∩ J)

private theorem overlap (ma : Maj s A) (hi : i ∈ s) (hj : j ∈ s) :
    ∃ a ∈ A, i ∈ a ∧ j ∈ a := by
  let L := A.filter (fun a => i ∈ a)
  let R := A.filter (fun a => j ∈ a)
  have hL : A.card < 2 * L.card := ma _ hi
  have hR : A.card < 2 * R.card := ma _ hj
  have h := card_union_add_card_inter L R
  have le := card_le_card (show L ∪ R ⊆ A from union_subset (filter_subset ..) (filter_subset ..))
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (L ∩ R).card by omega)
  obtain ⟨l,r⟩ := mem_inter.mp ha
  exact ⟨a,(mem_filter.mp l).1,(mem_filter.mp l).2,(mem_filter.mp r).2⟩

private theorem missing (chart : Chart s A I w b) (hi : i ∈ I) : ∃ a ∈ A, i ∉ a := by
  by_contra! h
  have e := chart.independent (fun x => if x = i then 1 else 0) (-1)
    (fun a ha => by simp [h a ha,hi]) i hi
  simp at e

/-- At a terminal exposure, the chosen negative row depends only on the prefix
and the single new pivot. Its prefix coefficients cannot all vanish. -/
theorem row (chart : Chart s A I w b) (ma : Maj s A)
    (stop : (fresh I J (w j)).card ≤ 1) (sub : J ⊆ I)
    (hi : i ∈ I) (out : i ∉ J) (hj : j ∈ s) (neg : w j i < 0) :
    (∀ a ∈ A, bit a j = b j + (∑ x ∈ a ∩ J, w j x) + bit a i * w j i) ∧
    ∃ x ∈ J, w j x ≠ 0 := by
  have fi : i ∈ fresh I J (w j) := mem_fresh.mpr ⟨hi,out,neg.ne⟩
  have eq (a) (ha : a ∈ A) :
      bit a j = b j + (∑ x ∈ a ∩ J, w j x) + bit a i * w j i := by
    have reduce : (∑ x ∈ a ∩ insert i J, w j x) = ∑ x ∈ a ∩ I, w j x := by
      apply sum_subset (inter_subset_inter (Subset.refl _) (insert_subset hi sub))
      intro x hx xn
      obtain ⟨xa,xi⟩ := mem_inter.mp hx
      by_contra h
      have xf : x ∈ fresh I J (w j) := mem_fresh.mpr ⟨xi,
        fun h => xn (mem_inter.mpr ⟨xa,mem_insert_of_mem h⟩),h⟩
      exact xn (mem_inter.mpr ⟨xa,mem_insert.mpr (Or.inl (card_le_one.mp stop _ xf _ fi))⟩)
    rw [chart.repr a ha j hj,← reduce]
    by_cases h : i ∈ a
    · have hset : a ∩ insert i J = insert i (a ∩ J) := by ext x; simp; grind
      rw [hset,sum_insert (by simp [out])]
      simp [bit,h]
      ring
    · have hset : a ∩ insert i J = a ∩ J := by ext x; simp; grind
      simp [hset,bit,h]
  refine ⟨eq,?_⟩
  by_contra! hz
  have zero (a : Finset α) : (∑ x ∈ a ∩ J, w j x) = 0 :=
    sum_eq_zero fun x hx => hz x (mem_inter.mp hx).2
  obtain ⟨a,ha,ia,ja⟩ := overlap ma (chart.sub hi) hj
  obtain ⟨d,hd,id⟩ := missing chart hi
  have ea := eq a ha
  have ed := eq d hd
  rw [zero] at ea ed
  simp [bit,ia,ja] at ea
  by_cases jd : j ∈ d <;> simp [bit,id,jd] at ed <;> linarith

/-- Erasing a nonzero coordinate is injective on the hyperplane. -/
private theorem half_cube {F : Finset (Finset α)} {u : α → ℝ} {z : ℝ} (hi : i ∈ J)
    (ne : u i ≠ 0) (sub : ∀ a ∈ F, a ⊆ J) (eq : ∀ a ∈ F, (∑ x ∈ a, u x) = z) :
    2 * F.card ≤ 2 ^ J.card := by
  have inj : Set.InjOn (fun a : Finset α => a.erase i) ↑F := by
    intro a ha d hd e
    change a.erase i = d.erase i at e
    have same := (eq a ha).trans (eq d hd).symm
    by_cases ia : i ∈ a <;> by_cases id : i ∈ d
    · exact (insert_erase ia).symm.trans ((congrArg (insert i) e).trans (insert_erase id))
    · have h := add_sum_erase a u ia
      rw [e,erase_eq_of_notMem id,same] at h
      exact (ne (add_right_cancel (h.trans (zero_add _).symm))).elim
    · have h := add_sum_erase d u id
      rw [← e,erase_eq_of_notMem ia,← same] at h
      exact (ne (add_right_cancel (h.trans (zero_add _).symm))).elim
    · rwa [erase_eq_of_notMem ia,erase_eq_of_notMem id] at e
  have hsub : F.image (fun a => a.erase i) ⊆ (J.erase i).powerset := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_powerset.mpr (erase_subset_erase _ (sub a ha))
  have h := card_le_card hsub
  rw [card_image_of_injOn inj,card_powerset] at h
  rw [← card_erase_add_one hi,pow_succ',Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
  exact h

/-- A new pivot contributes one continuation per prefix, plus at most half
the prefix cube in second continuations. -/
theorem unary (chart : Chart s A I w b) (ma : Maj s A)
    (stop : (fresh I J (w j)).card ≤ 1) (sub : J ⊆ I)
    (hi : i ∈ I) (out : i ∉ J) (hj : j ∈ s) (neg : w j i < 0) :
    ((proj A (insert i J)).card : ℚ) / 2 ^ (insert i J).card ≤
      ((proj A J).card : ℚ) / 2 ^ J.card / 2 + 1/4 := by
  obtain ⟨eq,x,hx,ne⟩ := row chart ma stop sub hi out hj neg
  let L := proj (A.filter (fun a => i ∉ a)) J
  let R := proj (A.filter (fun a => i ∈ a)) J
  have subL : L ⊆ proj A J := image_mono _ (filter_subset ..)
  have subR : R ⊆ proj A J := image_mono _ (filter_subset ..)
  have hsub : proj A (insert i J) ⊆ L ∪ R.image (insert i) := by
    intro p hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
    by_cases h : i ∈ a
    · exact mem_union_right _ (mem_image.mpr ⟨a ∩ J,
        mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,rfl⟩,by ext z; simp; grind⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩,by ext z; simp; grind⟩)
  have hs : ∀ a ∈ L ∩ R, a ⊆ J := by
    intro a ha
    obtain ⟨d,_,rfl⟩ := mem_image.mp (subL (mem_inter.mp ha).1)
    exact inter_subset_right
  have heq : ∀ p ∈ L ∩ R, (∑ z ∈ p, w j z) = 1 - b j := by
    intro p hp
    obtain ⟨pl,pr⟩ := mem_inter.mp hp
    obtain ⟨a,ha,ap⟩ := mem_image.mp pl
    obtain ⟨d,hd,dp⟩ := mem_image.mp pr
    obtain ⟨ha,ia⟩ := mem_filter.mp ha
    obtain ⟨hd,id⟩ := mem_filter.mp hd
    have ea := eq a ha
    have ed := eq d hd
    rw [ap] at ea
    rw [dp] at ed
    by_cases ja : j ∈ a <;> by_cases jd : j ∈ d <;>
      simp [bit,ia,id,ja,jd] at ea ed <;> linarith
  have half := half_cube hx ne hs heq
  have up := (card_le_card hsub).trans (card_union_le _ _)
  have low := card_le_card (union_subset subL subR)
  have add := card_union_add_card_inter L R
  have im : (R.image (insert i)).card ≤ R.card := card_image_le
  have nat : 2 * (proj A (insert i J)).card ≤ 2 * (proj A J).card + 2 ^ J.card := by omega
  have rat : 2 * ((proj A (insert i J)).card : ℚ) ≤
      2 * ((proj A J).card : ℚ) + 2 ^ J.card := by exact_mod_cast nat
  rw [card_insert_of_notMem out,pow_succ]
  field_simp
  linarith

end KiwiLean.R011.Cap
