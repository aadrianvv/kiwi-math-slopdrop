import KiwiLean.R011Forms
import KiwiLean.R011Peak
import KiwiLean.R011Count
import KiwiLean.R011Flip

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s I K : Finset α} {A B D : Finset (Finset α)}
    {P N : α → Finset α} {t : ℕ}

namespace Normal

private def blocks (I K : Finset α) (P N : α → Finset α) :=
  K.image (fun i => {i}) ∪ I.image (fun i => P i ∪ N i)

private theorem mem {d : Finset α} :
    d ∈ blocks I K P N ↔ (∃ i ∈ K, {i} = d) ∨ ∃ i ∈ I, P i ∪ N i = d := by
  simp only [blocks,mem_union,mem_image]

private theorem partition (box : Box s A I K P N)
    (normal : ∀ i ∈ I, (P i).card = 1 ∧ (N i).card = 1) :
    Blocks s (blocks I K P N) := by
  have fixed (i) (hi : i ∈ K) (j) (hj : j ∈ I) : Disjoint {i} (P j ∪ N j) :=
    disjoint_singleton_left.mpr fun h =>
      disjoint_left.mp box.fixed hi (mem_biUnion.mpr ⟨j,hj,h⟩)
  constructor
  · rw [← box.cover]
    ext x
    rw [mem_biUnion,mem_union]
    constructor
    · rintro ⟨d,hd,hx⟩
      rcases mem.mp hd with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
      · exact Or.inl ((mem_singleton.mp hx).symm ▸ hi)
      · exact Or.inr (mem_biUnion.mpr ⟨i,hi,hx⟩)
    · rintro (h|h)
      · exact ⟨{x},mem.mpr (Or.inl ⟨x,h,rfl⟩),mem_singleton_self x⟩
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
      exact ⟨_,mem.mpr (Or.inr ⟨i,hi,rfl⟩),hx⟩
  · intro d hd
    rcases mem.mp hd with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
    · simp
    · refine ⟨(box.sides i hi).1.mono subset_union_left,?_⟩
      rw [card_union_of_disjoint (box.sides i hi).2.2,(normal i hi).1,(normal i hi).2]
  · intro d hd e he ne
    rcases mem.mp hd with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem.mp he with ⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩
    · exact disjoint_singleton_left.mpr (fun h => ne (by rw [mem_singleton.mp h]))
    · exact fixed i hi j hj
    · exact (fixed j hj i hi).symm
    · exact box.dis i hi j hj (fun h => ne (by rw [h]))

private theorem trans_sub (box : Box s A I K P N)
    (normal : ∀ i ∈ I, (P i).card = 1 ∧ (N i).card = 1) :
    A ⊆ Trans (blocks I K P N) := by
  intro a ha
  obtain ⟨U,ui,eq⟩ := (box.members a).mp ha
  have ground : a ⊆ s := by
    rw [eq,← box.cover]
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ hx
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hx
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,ui hi,mem_union_left _ hp⟩)
    obtain ⟨i,hi,hn⟩ := mem_biUnion.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,(mem_sdiff.mp hi).1,mem_union_right _ hn⟩)
  refine mem_filter.mpr ⟨mem_powerset.mpr (by rw [(partition box normal).cover]; exact ground),?_⟩
  intro d hd
  rcases mem.mp hd with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · have ia : i ∈ a := eq.symm ▸ mem_union_left _ (mem_union_left _ hi)
    rw [inter_eq_right.mpr (singleton_subset_iff.mpr ia),card_singleton]
  have e : a ∩ (P i ∪ N i) = if i ∈ U then P i else N i := by
    ext x
    constructor
    · intro hx
      obtain ⟨xa,xd⟩ := mem_inter.mp hx
      have uniq (j) (hj : j ∈ I) (xj : x ∈ P j ∪ N j) : j = i :=
        by_contra fun ne => disjoint_left.mp (box.dis j hj i hi ne) xj xd
      rw [eq] at xa
      rcases mem_union.mp xa with h | h
      · rcases mem_union.mp h with h | h
        · exact (disjoint_left.mp box.fixed h (mem_biUnion.mpr ⟨i,hi,xd⟩)).elim
        obtain ⟨j,hj,hp⟩ := mem_biUnion.mp h
        obtain rfl := uniq j (ui hj) (mem_union_left _ hp)
        simpa [hj] using hp
      obtain ⟨j,hj,hn⟩ := mem_biUnion.mp h
      obtain ⟨ji,ju⟩ := mem_sdiff.mp hj
      obtain rfl := uniq j ji (mem_union_right _ hn)
      simpa [ju] using hn
    · rw [eq]
      split
      · rename_i h
        exact fun hx => mem_inter.mpr ⟨mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨i,h,hx⟩)),mem_union_left _ hx⟩
      · rename_i h
        exact fun hx => mem_inter.mpr ⟨mem_union_right _
          (mem_biUnion.mpr ⟨i,mem_sdiff.mpr ⟨hi,h⟩,hx⟩),mem_union_right _ hx⟩
  rw [e]
  split; exacts [(normal i hi).1,(normal i hi).2]

private theorem closed_blocks
    (normal : ∀ i ∈ I, (P i).card = 1 ∧ (N i).card = 1)
    {b : Finset α} (balance : ∀ i ∈ I, (b ∩ P i).card = (b ∩ N i).card)
    (d) (hd : d ∈ blocks I K P N) (x) (hx : x ∈ d) (xb : x ∈ b) : d ⊆ b := by
  rcases mem.mp hd with ⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩
  · rw [← mem_singleton.mp hx]
    exact singleton_subset_iff.mpr xb
  have eq := balance i hi
  have pos : 1 ≤ (b ∩ P i).card := by
    rcases mem_union.mp hx with hp | hn
    · exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,hp⟩⟩
    rw [eq]
    exact card_pos.mpr ⟨x,mem_inter.mpr ⟨xb,hn⟩⟩
  have ep : b ∩ P i = P i := eq_of_subset_of_card_le inter_subset_right
    (by rw [(normal i hi).1]; exact pos)
  have en : b ∩ N i = N i := eq_of_subset_of_card_le inter_subset_right
    (by rw [(normal i hi).2,← eq]; exact pos)
  exact union_subset (inter_eq_right.mp ep) (inter_eq_right.mp en)

private theorem opt_le (n t : ℕ) : opt n t ≤ 2^n * c t := by
  by_cases hn : 2*t ≤ n+1
  · exact (opt_high hn).le
  have step := opt_le (n+1) t
  rw [pow_succ] at step
  linarith [opt_double n t]
termination_by 2*t - n

private theorem peak {n : ℕ} (ht : t ≤ n) (le : 2^n * c t ≤ (n.choose t : ℚ)) :
    n = 2*t - 1 ∨ n = 2*t := by
  have up := (choose_eq_opt_iff ht).mp (le_antisymm (choose_le_opt n t) ((opt_le n t).trans le))
  by_contra! h
  have step := opt_le (n+1) t
  rw [pow_succ] at step
  linarith [opt_double_strict (n := n) (t := t) (by omega) (by omega), choose_le_opt n t]

/-- Equality in the product uses both full families and occurs at one
of the two maximizing block counts. -/
private theorem core_of_sub (part : Blocks s D) (at' : A ⊆ Trans D) (bl : B ⊆ Level D t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (eq : (A.card : ℚ)*B.card = opt s.card t) :
    Core s A B t := by
  have pos : 0 < (A.card : ℚ) * B.card := eq.symm ▸ opt_pos (by omega : t ≤ s.card)
  have pos' : 0 < A.card * B.card := by exact_mod_cast pos
  have ap : 0 < A.card := Nat.pos_of_ne_zero (fun e => by simp [e] at pos')
  have bp : 0 < B.card := Nat.pos_of_ne_zero (fun e => by simp [e] at pos')
  have ac := card_le_card at'
  have bc := card_le_card bl
  have tc : ((Trans D).card : ℚ) * 2^D.card = 2^s.card := by exact_mod_cast part.trans_card
  have full : (A.card : ℚ) * B.card = ((Trans D).card : ℚ) * (2^D.card * c t) := by
    rw [eq,opt_high hn,← tc,mul_assoc]
  have low : (A.card : ℚ) * B.card ≤ ((Trans D).card : ℚ) * (D.card.choose t : ℚ) := by
    rw [part.level_card] at bc
    exact_mod_cast Nat.mul_le_mul ac bc
  have le : 2^D.card * c t ≤ (D.card.choose t : ℚ) := by
    rw [full] at low
    exact le_of_mul_le_mul_left low (by exact_mod_cast ap.trans_le ac)
  have high := (choose_le_opt D.card t).trans (opt_le _ _)
  have tp : t ≤ D.card := by
    by_contra! h
    rw [part.level_card,Nat.choose_eq_zero_of_lt h] at bc
    omega
  have prod : A.card * B.card = (Trans D).card * (Level D t).card := by
    rw [part.level_card]
    rw [le_antisymm le high] at full
    exact_mod_cast full
  refine ⟨D,part,peak tp le,eq_of_subset_of_card_le at' ?_,eq_of_subset_of_card_le bl ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ bp
    exact (Nat.mul_le_mul_left _ bc).trans prod.ge
  · apply Nat.le_of_mul_le_mul_left _ ap
    exact (Nat.mul_le_mul_right _ ac).trans prod.ge

end Normal

/-- Each fixed point gives a singleton block. On a two-point block,
balance forces every member of B to take both points or neither. -/
theorem normal_box (box : Box s A I K P N) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hn : 2*t ≤ s.card+1) (eq : (A.card : ℚ)*B.card = opt s.card t)
    (normal : ∀ i ∈ I, (P i).card = 1 ∧ (N i).card = 1) : Core s A B t := by
  let D := Normal.blocks I K P N
  have part : Blocks s D := Normal.partition box normal
  have at' : A ⊆ Trans D := Normal.trans_sub box normal
  apply Normal.core_of_sub part at' _ ht hn eq
  intro b bm
  let L := D.filter (fun d => d ⊆ b)
  have cover : L.biUnion id = b := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd,xd⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hd).2 xd
    · intro xb
      have xs := hb b bm xb
      rw [← part.cover] at xs
      obtain ⟨d,hd,xd⟩ := mem_biUnion.mp xs
      have sub := Normal.closed_blocks normal (fun i hi => box.balance h i hi b bm) d hd x xd xb
      exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,sub⟩,xd⟩
  have level : b ∈ Level D L.card :=
    mem_image.mpr ⟨L,mem_powersetCard.mpr ⟨filter_subset ..,rfl⟩,cover⟩
  have an : A.Nonempty := ⟨_,(box.members _).mpr ⟨∅,empty_subset _,rfl⟩⟩
  obtain ⟨a,am⟩ := an
  have size := (part.cross L.card a (at' am) b level).symm.trans (h a am b bm)
  exact size ▸ level

#print axioms normal_box
end KiwiLean.R011
