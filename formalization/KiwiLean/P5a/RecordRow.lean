import KiwiLean.P5a.RecordGreedy

/-! Locally certified slots in chronological order. Within a level
the zero-based ordinal increases strictly, even after thinning. -/
namespace KiwiLean.P5a.Replay
open Finset
open scoped Classical
noncomputable section

def Slot (K : ℕ) (A : ℝ) (w : Word) (i : ℕ) : Prop :=
  i < w.length ∧ w[i]? = some true ∧
  ∃ p u : Word, (w.take i).reverse = p ++ u ∧ Safe A p ∧ Wide (K:ℝ) p

def loc (x : ℤ) (w : Word) (i : ℕ) := x + height true (w.take i)

def Before (a b : ℤ) (i j : ℕ) : Prop := (a = b ∧ i < j) ∨ a < b

structure Row (b K : ℕ) (A : ℝ) (h x : ℤ) (w : Word) (S : Finset ℕ) (f : ℕ → ℕ) : Prop where
  good : ∀ i ∈ S, Slot K A w i
  low : ∀ i ∈ S, h ≤ loc x w i
  small : ∀ i ∈ S, f i < b
  order : ∀ i ∈ S, ∀ j ∈ S, i < j → Before (loc x w i) (loc x w j) (f i) (f j)

variable {b K i j : ℕ} {A : ℝ} {w p t : Word} {h x : ℤ} {S T : Finset ℕ} {f g : ℕ → ℕ}

theorem Slot.after (hi : Slot K A p i) (t : Word) : Slot K A (p++t) i := by
  refine ⟨by have hh := hi.1; simp only [List.length_append]; omega,?_⟩
  rw [List.getElem?_append_left hi.1,List.take_append_of_le_length hi.1.le]
  exact hi.2

theorem take_shift (p t : Word) (i : ℕ) : (p++t).take (p.length+i) = p ++ t.take i := by
  rw [List.take_append,List.take_of_length_le (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem Slot.shift (hi : Slot K A t i) (p : Word) : Slot K A (p++t) (p.length+i) := by
  obtain ⟨hi,hb,q,u,he,hq,hw⟩ := hi
  refine ⟨by simpa using hi,?_,q,u ++ p.reverse,?_,hq,hw⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,hb]
  · rw [take_shift,List.reverse_append,he,List.append_assoc]

theorem loc_shift (x : ℤ) (p t : Word) (i : ℕ) :
    loc x (p++t) (p.length+i) = loc (x+height true p) t i := by
  rw [loc,loc,take_shift,height_add,add_assoc]

theorem loc_early (x : ℤ) (t : Word) (hi : i < p.length) :
    loc x (p++t) i = loc x p i := by
  rw [loc,loc,List.take_append_of_le_length hi.le]

theorem row_nil (b K : ℕ) (A : ℝ) (h x : ℤ) (w : Word) :
    Row b K A h x w ∅ (fun _ ↦ 0) := by constructor <;> simp

theorem Row.promote (hT : Row b K A (h+1) x w T g) : Row b K A h x w T g :=
  ⟨hT.good,fun j hj ↦ (show h ≤ h+1 by omega).trans (hT.low j hj),hT.small,hT.order⟩

theorem Row.shift (hT : Row b K A h (x+height true p) t T g) :
    ∃ U f, Row b K A h x (p++t) U f ∧ U.card = T.card ∧ ∀ i ∈ U, p.length ≤ i := by
  let U := T.image (p.length + ·)
  let f := fun j ↦ g (j-p.length)
  have he (j : ℕ) : f (p.length+j) = g j := by simp [f]
  have hx : ∀ i ∈ U, p.length ≤ i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact Nat.le_add_right _ _
  refine ⟨U,f,⟨?_,?_,?_,?_⟩,card_image_of_injective _ (fun _ _ h' ↦ Nat.add_left_cancel h'),hx⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hT.good i hi).shift p
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [loc_shift]
    exact hT.low i hi
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    rw [he]; exact hT.small i hi
  · intro i hi j hj hij
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hj
    rw [loc_shift,loc_shift,he,he]
    exact hT.order r hr s hs (by omega)

theorem Row.cat (hS : Row b K A h x p S f) (htop : ∀ i ∈ S, loc x p i = h)
    (hT : Row b K A (h+1) (x+height true p) t T g) :
    ∃ U l, Row b K A h x (p++t) U l ∧ U.card = S.card + T.card := by
  obtain ⟨V,l,hV,hv,hafter⟩ := hT.shift
  have hd : Disjoint S V := by
    refine disjoint_left.mpr ?_
    intro i hi hv'
    have hh := hV.low i hv'
    rw [loc_early x t (hS.good i hi).1,htop i hi] at hh
    omega
  have he (i : ℕ) (hi : i ∈ S) : loc x (p++t) i = h :=
    (loc_early _ _ (hS.good i hi).1).trans (htop _ hi)
  have hn (i : ℕ) (hi : i ∈ V) : i ∉ S := fun hs ↦ disjoint_left.mp hd hs hi
  let j := fun i ↦ if i ∈ S then f i else l i
  refine ⟨S ∪ V,j,⟨?_,?_,?_,?_⟩,by rw [card_union_of_disjoint hd,hv]⟩
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (hS.good i hi).after t
    · exact hV.good i hi
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact (he _ hi).ge
    · exact hV.promote.low _ hi
  · intro i hi
    rcases mem_union.mp hi with hi | hi
    · simpa only [j,ite_eq_left hi] using hS.small i hi
    · simpa only [j,ite_eq_right (hn _ hi)] using hV.small i hi
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · simpa only [j,ite_eq_left ha,ite_eq_left hb,loc_early x t (hS.good a ha).1,
        loc_early x t (hS.good b hb).1] using hS.order a ha b hb hab
    · right
      rw [he _ ha]
      exact lt_of_lt_of_le (by omega : h < h+1) (hV.low b hb)
    · exact False.elim (by have := hafter a ha; have := (hS.good b hb).1; omega)
    · simpa only [j,ite_eq_right (hn _ ha),ite_eq_right (hn _ hb)] using hV.order a ha b hb hab

theorem picks_loc (hi : i ∈ picks b K A w) (x : ℤ) : loc x w i = x := by
  rw [loc,(used_return (mem_filter.mp hi).1).2.1.1,add_zero]

theorem picks_row (b K : ℕ) (A : ℝ) (x : ℤ) (w : Word) :
    Row b K A x x w (picks b K A w) (fun i ↦ visits (w.take i)) := by
  constructor
  · intro i hi
    obtain ⟨h,hb,hu,hs⟩ := mem_filter.mp hi
    have hh := used_return h
    exact ⟨hh.1,hb,_,[],(List.append_nil _).symm,hs,wide_of_seen hh.2.1.1 hu⟩
  · exact fun _ hi ↦ (picks_loc hi x).ge
  · exact fun _ hi ↦ (used_return (mem_filter.mp hi).1).2.2
  · intro i hi j hj hij
    rw [picks_loc hi,picks_loc hj]
    refine Or.inl ⟨rfl,lt_of_le_of_ne ?_ ?_⟩
    · rw [take_between hij.le w]
      exact visits_mono _ _
    · intro he
      obtain ⟨hi',hu,_⟩ := used_return (mem_filter.mp hi).1
      obtain ⟨hj',hv,_⟩ := used_return (mem_filter.mp hj).1
      have he' : visits (w.take i) = visits (w.take j) := he
      rw [← he'] at hv
      exact hij.ne ((return_free _).unique hi'.le hj'.le hu hv)

#print axioms picks_row
end
end KiwiLean.P5a.Replay
