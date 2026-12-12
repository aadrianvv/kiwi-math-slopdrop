import KiwiLean.R011Chart
import KiwiLean.R011Constants

namespace KiwiLean.R011
open Finset
variable {α : Type} [DecidableEq α] {s : Finset α} {A B : Finset (Finset α)} {t : ℕ}

/-- The family through x, with x removed. -/
private def through (A : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  (A.filter (fun a => x ∈ a)).image (fun a => a.erase x)

private theorem through_card (A : Finset (Finset α)) (x : α) :
    (through A x).card = (A.filter (fun a => x ∈ a)).card := by
  apply card_image_iff.mpr
  intro a ha b hb eq
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  change a.erase x = b.erase x at eq
  exact (insert_erase ha').symm.trans ((congrArg (insert x) eq).trans (insert_erase hb'))

private theorem through_ground (ha : OnGround s A) (x : α) : OnGround (s.erase x) (through A x) := by
  intro a h
  obtain ⟨c,hc,rfl⟩ := mem_image.mp h
  exact erase_subset_erase x (ha c (mem_filter.mp hc).1)

private theorem through_cross (h : Cross A B t) (x : α) :
    Cross (through A x) (through B x) (t-1) := by
  intro a₀ ha₀ b₀ hb₀
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ha₀
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hb₀
  obtain ⟨aA,xa⟩ := mem_filter.mp ha
  obtain ⟨bB,xb⟩ := mem_filter.mp hb
  have eq : a.erase x ∩ b.erase x = (a ∩ b).erase x := by
    ext y
    simp only [mem_erase,mem_inter]
    tauto
  rw [eq,card_erase_of_mem (mem_inter.mpr ⟨xa,xb⟩),h a aA b bB]

/-- Count triples consisting of a cross pair and a point of its intersection. -/
private theorem through_sum (ha : OnGround s A) (h : Cross A B t) :
    (∑ x ∈ s, (through A x).card * (through B x).card) = A.card * B.card * t := by
  calc
    _ = ∑ x ∈ s, ∑ p ∈ A ×ˢ B, if x ∈ p.1 ∧ x ∈ p.2 then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      rw [through_card,through_card,← card_product,← filter_product,card_filter]
    _ = ∑ _p ∈ A ×ˢ B, t := by
      rw [sum_comm]
      apply sum_congr rfl
      rintro ⟨a,b⟩ hp
      obtain ⟨aA,bB⟩ := mem_product.mp hp
      have eq : s.filter (fun x => x ∈ a ∧ x ∈ b) = a ∩ b := by
        ext x
        rw [mem_filter,mem_inter]
        exact ⟨And.right,fun p => ⟨ha a aA p.1,p⟩⟩
      change (∑ x ∈ s, if x ∈ a ∧ x ∈ b then 1 else 0) = t
      rw [← card_filter,eq,h a aA b bB]
    _ = _ := by rw [sum_const,smul_eq_mul,card_product]

private theorem through_singleton {x : α} (hx : x ∈ s) (h : through A x = {s.erase x}) :
    s ∈ A ∧ ∀ a ∈ A, x ∈ a → a = s := by
  have all (a : Finset α) (ha : a ∈ A) (xa : x ∈ a) : a = s := by
    have mem : a.erase x ∈ through A x := mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,xa⟩,rfl⟩
    rw [h,mem_singleton] at mem
    exact (insert_erase xa).symm.trans ((congrArg (insert x) mem).trans (insert_erase hx))
  refine ⟨?_,all⟩
  have mem : s.erase x ∈ through A x := h.symm ▸ mem_singleton_self _
  obtain ⟨a,ha,_⟩ := mem_image.mp mem
  obtain ⟨aA,xa⟩ := mem_filter.mp ha
  exact all a aA xa ▸ aA

/-- Once one family contains s, every slice either fixes its member to s
or puts s in both families, in which case t equals the whole ground size. -/
private theorem orient_small (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (ht : 0 < t) (hs : t ≤ s.card) (e : A.card*B.card = s.card.choose t)
    (sa : s ∈ A) (loc : ∀ x ∈ s, through A x = {s.erase x} ∨ through B x = {s.erase x}) :
    A = {s} ∧ B = s.powersetCard t := by
  have pos : 0 < A.card*B.card := e.symm ▸ Nat.choose_pos hs
  obtain ⟨b,hb'⟩ := card_pos.mp (Nat.pos_of_mul_pos_left pos)
  have ae : A = {s} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr sa)
    intro a aA
    obtain ⟨x,hx⟩ := card_pos.mp ((h a aA b hb').symm ▸ ht : 0 < (a ∩ b).card)
    have xa := (mem_inter.mp hx).1
    have xs := ha a aA xa
    rw [mem_singleton]
    rcases loc x xs with la | lb
    · exact (through_singleton xs la).2 a aA xa
    · have sb := (through_singleton xs lb).1
      have size := h s sa s sb
      have ac := h a aA s sb
      rw [inter_self] at size
      rw [inter_eq_left.mpr (ha a aA)] at ac
      exact eq_of_subset_of_card_le (ha a aA) (size.trans ac.symm).le
  refine ⟨ae,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    have hy' := h s sa y hy
    rw [inter_eq_right.mpr (hb y hy)] at hy'
    exact mem_powersetCard.mpr ⟨hb y hy,hy'⟩
  · rw [ae,card_singleton,one_mul] at e
    rw [card_powersetCard,e]

/-- For a ground set strictly below the threshold, the bound and its
equality cases follow by averaging the smaller intersections through x. -/
theorem small_bound (ha : OnGround s A) (hb : OnGround s B) (h : Cross A B t)
    (hn : s.card+1 < 2*t)
    (ih : ∀ (u : Finset α) (C D : Finset (Finset α)), u.card+1 = s.card →
      OnGround u C → OnGround u D → Cross C D (t-1) →
      C.card*D.card ≤ u.card.choose (t-1) ∧
        (C.card*D.card = u.card.choose (t-1) → t-1 ≤ u.card →
          ((C = {u} ∧ D = u.powersetCard (t-1)) ∨
           (D = {u} ∧ C = u.powersetCard (t-1))))) :
    A.card*B.card ≤ s.card.choose t ∧
      (A.card*B.card = s.card.choose t → t ≤ s.card →
        ((A = {s} ∧ B = s.powersetCard t) ∨ (B = {s} ∧ A = s.powersetCard t))) := by
  have ht : 0 < t := by omega
  have step (x : α) (hx : x ∈ s) :=
    ih (s.erase x) (through A x) (through B x) (card_erase_add_one hx)
      (through_ground ha x) (through_ground hb x) (through_cross h x)
  have bound (x : α) (hx : x ∈ s) :
      (through A x).card * (through B x).card ≤ (s.card-1).choose (t-1) := by
    simpa only [card_erase_of_mem hx] using (step x hx).1
  have total : (∑ _x ∈ s, (s.card-1).choose (t-1)) = s.card.choose t * t := by
    rw [sum_const,smul_eq_mul]
    simpa only [Nat.choose_one_right] using (Nat.choose_mul (n := s.card) (k := t) (s := 1) ht).symm
  have count := through_sum ha h
  constructor
  · have le := sum_le_sum bound
    rw [count,total] at le
    exact Nat.le_of_mul_le_mul_right le ht
  intro e hs
  have exact_slices := (sum_eq_sum_iff_of_le bound).mp (by rw [count,total,e])
  have loc (x : α) (hx : x ∈ s) : through A x = {s.erase x} ∨ through B x = {s.erase x} := by
    have hc := card_erase_of_mem hx
    have eq := exact_slices x hx
    rw [← hc] at eq
    exact ((step x hx).2 eq (by omega)).imp And.left And.left
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le ht hs)
  rcases loc x hx with la | lb
  · exact Or.inl (orient_small ha hb h ht hs e (through_singleton hx la).1 loc)
  · have h' : Cross B A t := fun b bB a aA => by rw [inter_comm,h a aA b bB]
    exact Or.inr (orient_small hb ha h' ht hs (by rw [Nat.mul_comm,e])
      (through_singleton hx lb).1 (fun y hy => (loc y hy).symm))

#print axioms small_bound

end KiwiLean.R011
