import Mathlib.Order.Fin.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Subtype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Pi
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace KiwiLean.Wave45_3

/-- An n-by-n box with an extra cell above column c. Indices start at zero. -/
structure Cell (n : ℕ) (c : Fin n) where
  row : Fin (n+1)
  col : Fin n
  last_col : row.val = n → col = c

variable {n : ℕ} {c : Fin n}

def marked (r : Fin (n+1)) : Cell n c := ⟨r,c,fun _ => rfl⟩

@[ext] theorem Cell.ext_coords {a b : Cell n c} (hr : a.row = b.row) (hc : a.col = b.col) :
    a = b := by cases a; cases b; cases hr; cases hc; rfl

/-- The properties used by the row-major witness construction. -/
structure Placed (n : ℕ) (c : Fin n) where
  pos : Cell n c → ℕ
  value : Cell n c → ℕ
  coordinate_pos : ∀ a b, a.row ≤ b.row → a.col ≤ b.col → a ≠ b → pos a < pos b
  value_iff : ∀ a b, value a < value b ↔ b.col < a.col ∨ a.col = b.col ∧ a.row < b.row
  delayed_right : ∀ a, c < a.col → ∀ r : Fin (n+1), r.val = a.row.val + 1 →
    pos (marked (c := c) r) < pos a

theorem Placed.incr_row (P : Placed n c) {a b : Cell n c}
    (hp : P.pos a < P.pos b) (hv : P.value a < P.value b) :
    a.row < b.row := by
  rcases (P.value_iff a b).mp hv with h | ⟨_,h⟩
  · by_contra hn
    have hh := P.coordinate_pos b a (le_of_not_gt hn) h.le
      (fun he => (ne_of_lt h) (congrArg Cell.col he))
    exact (not_lt_of_gt hp) hh
  · exact h

theorem Placed.decr_col (P : Placed n c) {a b : Cell n c}
    (hp : P.pos a < P.pos b) (hv : P.value b < P.value a) :
    a.col < b.col := by
  rcases (P.value_iff b a).mp hv with h | ⟨hc,hr⟩
  · exact h
  · have hh := P.coordinate_pos b a hr.le hc.le
      (fun he => (ne_of_lt hr) (congrArg Cell.row he))
    exact (not_lt_of_gt hp hh).elim

theorem Placed.no_decreasing (P : Placed n c) (f : Fin (n+1) → Cell n c)
    (hp : StrictMono (P.pos ∘ f)) (hv : StrictAnti (P.value ∘ f)) : False := by
  have h : StrictMono (fun i => (f i).col) := fun _ _ he => P.decr_col (hp he) (hv he)
  exact (not_le_of_gt (Nat.lt_succ_self n)) (by
    simpa using Fintype.card_le_of_injective _ h.injective)

theorem fin_strictMono_self {m : ℕ} {f : Fin m → Fin m} (hf : StrictMono f) : f = id := by
  have h (i : Fin m) : i ≤ f i := hf.id_le i
  have hrev : StrictMono (Fin.rev ∘ f ∘ Fin.rev) :=
    Fin.rev_strictAnti.comp (hf.comp_strictAnti Fin.rev_strictAnti)
  funext i
  apply le_antisymm ?_ (h i)
  have he := hrev.id_le (Fin.rev i)
  change Fin.rev i ≤ Fin.rev (f (Fin.rev (Fin.rev i))) at he
  simpa using he

theorem Placed.unique_increasing (P : Placed n c) (f : Fin (n+1) → Cell n c)
    (hp : StrictMono (P.pos ∘ f)) (hv : StrictMono (P.value ∘ f)) :
    f = marked := by
  have hrows : (fun i => (f i).row) = id := fin_strictMono_self
    (fun _ _ h => P.incr_row (hp h) (hv h))
  have hr (i : Fin (n+1)) : (f i).row = i := congrFun hrows i
  have main (k : ℕ) : ∀ i : Fin (n+1), i.val + k = n → f i = marked i := by
    induction k with
    | zero =>
      intro i hi
      apply Cell.ext_coords (hr i)
      exact (f i).last_col (by rw [hr i]; omega)
    | succ k ih =>
      intro i hi
      let j : Fin (n+1) := ⟨i.val + 1, by omega⟩
      have ij : i < j := by change i.val < i.val + 1; omega
      have hj : f j = marked j := ih j (by change i.val+1+k=n; omega)
      have hd := (P.value_iff (f i) (f j)).mp (hv ij)
      rw [hj] at hd
      change c < (f i).col ∨ (f i).col = c ∧ (f i).row < j at hd
      rcases hd with hh | ⟨he,_⟩
      · have hjv : j.val = (f i).row.val + 1 := by rw [hr i]
        have hbad := P.delayed_right (f i) hh j hjv
        exact (not_lt_of_gt (show P.pos (f i) < P.pos (marked j) from hj ▸ hp ij) hbad).elim
      · exact Cell.ext_coords (hr i) he
  funext i
  exact main (n-i.val) i (by have := i.isLt; omega)

theorem Placed.marked_increasing (P : Placed n c) :
    StrictMono (P.pos ∘ marked) ∧ StrictMono (P.value ∘ marked) := by
  refine ⟨?_,?_⟩
  · intro i j h
    exact P.coordinate_pos (marked i) (marked j) h.le le_rfl
      (fun he => h.ne (congrArg Cell.row he))
  · intro i j h
    exact (P.value_iff (marked i) (marked j)).mpr (Or.inr ⟨rfl,h⟩)


open Finset

def offSlots {m N : ℕ} (e : Fin m ↪o Fin N) : Finset (Fin N) :=
  (Finset.univ.image e)ᶜ

theorem card_offSlots {m N : ℕ} (e : Fin m ↪o Fin N) :
    (offSlots e).card = N - m := by
  simp [offSlots, Finset.card_compl, Finset.card_image_of_injective _ e.injective]

theorem off_before_iff {m N : ℕ} (e : Fin m ↪o Fin N) (r : Fin m)
    (j : Fin (N-m)) :
    (offSlots e).orderEmbOfFin (card_offSlots e) j < e r ↔ j.val + r.val < (e r).val := by
  classical
  let A := offSlots e
  let f := A.orderEmbOfFin (card_offSlots e)
  let B : Finset (Fin (N-m)) := Finset.univ.filter (fun i => f i < e r)
  have he : Finset.univ.image e ∩ Finset.Iio (e r) = (Finset.Iio r).image e := by
    ext x; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨⟨a,rfl⟩,h⟩
      exact ⟨a,e.lt_iff_lt.mp h,rfl⟩
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,rfl⟩, e.strictMono h⟩
  have hf : A ∩ Finset.Iio (e r) = B.image f := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Iio, Finset.mem_image, B, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hsurj := A.range_orderEmbOfFin (card_offSlots e)
      obtain ⟨i,hi⟩ : x ∈ Set.range f := by
        change x ∈ Set.range (A.orderEmbOfFin (card_offSlots e))
        rw [hsurj]
        exact hx.1
      exact ⟨i,hi.symm ▸ hx.2,hi⟩
    · rintro ⟨i,h,rfl⟩
      exact ⟨A.orderEmbOfFin_mem _ i,h⟩
  have hpart : (A ∩ Finset.Iio (e r)) ∪ (Finset.univ.image e ∩ Finset.Iio (e r)) =
      Finset.Iio (e r) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, A, offSlots, Finset.mem_compl]
    tauto
  have hdis : Disjoint (A ∩ Finset.Iio (e r)) (Finset.univ.image e ∩ Finset.Iio (e r)) := by
    apply Finset.disjoint_left.mpr
    intro x h1 h2
    exact (Finset.mem_compl.mp (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).1
  have hcnt := Finset.card_union_of_disjoint hdis
  rw [hpart,hf,he,Finset.card_image_of_injective _ f.injective,
    Finset.card_image_of_injective _ e.injective, Fin.card_Iio, Fin.card_Iio] at hcnt
  change f j < e r ↔ _
  constructor
  · intro hj
    have hu : Finset.Iic j ⊆ B := by
      intro i hi
      have hij := Finset.mem_Iic.mp hi
      simpa only [B, Finset.mem_filter, Finset.mem_univ, true_and] using
        (f.monotone hij).trans_lt hj
    have h := Finset.card_le_card hu
    rw [Fin.card_Iic] at h
    omega
  · intro hj
    by_contra hn
    have hu : B ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      by_contra hji
      have hfij := f.monotone (le_of_not_gt hji)
      have hi' : f i < e r := (Finset.mem_filter.mp hi).2
      exact hn (hfij.trans_lt hi')
    have h := Finset.card_le_card hu
    rw [Fin.card_Iio] at h
    omega


def valueIndex (a : Cell n c) : ℕ := (n - 1 - a.col.val)*(n+1) + a.row.val

theorem valueIndex_lt (a b : Cell n c) :
    valueIndex a < valueIndex b ↔ b.col < a.col ∨ a.col = b.col ∧ a.row < b.row := by
  have ha := a.col.isLt
  have hb := b.col.isLt
  have har := a.row.isLt
  have hbr := b.row.isLt
  have cross (a b : Cell n c) (h : b.col < a.col) : valueIndex a < valueIndex b := by
    have ha := a.col.isLt
    have har := a.row.isLt
    have hh : b.col.val < a.col.val := h
    have hi : n - 1 - a.col.val + 1 ≤ n - 1 - b.col.val := by omega
    have hm := Nat.mul_le_mul_right (n+1) hi
    rw [Nat.add_mul, Nat.one_mul] at hm
    unfold valueIndex
    omega
  constructor
  · intro h
    rcases lt_trichotomy b.col a.col with hh|hh|hh
    · exact Or.inl hh
    · exact Or.inr ⟨hh.symm, by
        unfold valueIndex at h
        rw [hh] at h
        exact Nat.lt_of_add_lt_add_left h⟩
    · exact (not_lt_of_gt (cross b a hh) h).elim
  · rintro (h | ⟨hc,hr⟩)
    · exact cross a b h
    · unfold valueIndex; rw [hc]; exact Nat.add_lt_add_left hr _

def leftWidth (c : Fin n) : ℕ := c.val
def rightWidth (c : Fin n) : ℕ := n - 1 - c.val

theorem widths (c : Fin n) : leftWidth c + rightWidth c = n - 1 := by
  unfold leftWidth rightWidth
  have := c.isLt
  omega

def offIndex (a : Cell n c) : ℕ :=
  if a.col < c then a.row.val * leftWidth c + a.col.val
  else n * leftWidth c + a.row.val * rightWidth c + (a.col.val - c.val - 1)

theorem offIndex_left (a : Cell n c) (h : a.col < c) :
    offIndex a = a.row.val * leftWidth c + a.col.val := by simp [offIndex, h]

theorem offIndex_right (a : Cell n c) (h : c < a.col) :
    offIndex a = n * leftWidth c + a.row.val * rightWidth c + (a.col.val - c.val - 1) := by
  simp [offIndex, not_lt_of_gt h]

theorem offIndex_left_bound (a : Cell n c) (h : a.col < c) :
    offIndex a < (a.row.val + 1) * leftWidth c := by
  rw [offIndex_left a h, Nat.add_mul, Nat.one_mul]
  exact Nat.add_lt_add_left h _

theorem offIndex_right_bound (a : Cell n c) (h : c < a.col) :
    offIndex a < n * leftWidth c + (a.row.val + 1) * rightWidth c := by
  rw [offIndex_right a h, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  apply Nat.add_lt_add_left
  have ha := a.col.isLt
  have h' : c.val < a.col.val := h
  unfold rightWidth
  omega

theorem offIndex_lt_total (a : Cell n c) (h : a.col ≠ c) :
    offIndex a < n * n + 1 - (n+1) := by
  have hrow : a.row.val + 1 ≤ n := by
    have := a.row.isLt
    by_contra hn
    exact h (a.last_col (by omega))
  have hs : n * n + 1 - (n+1) = n*leftWidth c + n*rightWidth c := by
    rw [← Nat.mul_add, widths, Nat.mul_sub, Nat.mul_one]
    omega
  rw [hs]
  rcases lt_or_gt_of_ne h with h | h
  · exact (offIndex_left_bound a h).trans_le
      ((Nat.mul_le_mul_right _ hrow).trans (Nat.le_add_right _ _))
  · exact (offIndex_right_bound a h).trans_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hrow) _)

theorem offIndex_lt_of_coord {a b : Cell n c} (ha : a.col ≠ c) (hb : b.col ≠ c)
    (hr : a.row ≤ b.row) (hc : a.col ≤ b.col) (hne : a ≠ b) :
    offIndex a < offIndex b := by
  rcases lt_or_gt_of_ne ha with hal | har <;> rcases lt_or_gt_of_ne hb with hbl | hbr
  · rcases lt_or_eq_of_le hr with h | h
    · refine (offIndex_left_bound a hal).trans_le ?_
      rw [offIndex_left b hbl]
      exact (Nat.mul_le_mul_right _ (show a.row.val + 1 ≤ b.row.val from h)).trans
        (Nat.le_add_right _ _)
    · have hlt : a.col < b.col := lt_of_le_of_ne hc
        (fun e => hne (Cell.ext_coords h e))
      rw [offIndex_left a hal, offIndex_left b hbl,h]
      exact Nat.add_lt_add_left hlt _
  · have hrow : a.row.val + 1 ≤ n := by
      have := a.row.isLt
      by_contra hn
      exact ha (a.last_col (by omega))
    refine (offIndex_left_bound a hal).trans_le ?_
    rw [offIndex_right b hbr]
    exact (Nat.mul_le_mul_right _ hrow).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  · exact (not_lt_of_ge hc (hbl.trans har)).elim
  · rcases lt_or_eq_of_le hr with h | h
    · refine (offIndex_right_bound a har).trans_le ?_
      rw [offIndex_right b hbr]
      exact (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (show a.row.val+1 ≤ b.row.val from h)) _).trans (Nat.le_add_right _ _)
    · have hlt : a.col.val < b.col.val := lt_of_le_of_ne hc
        (fun e => hne (Cell.ext_coords h (Fin.ext e)))
      rw [offIndex_right a har, offIndex_right b hbr,h]
      have hca : c.val < a.col.val := har
      omega

def Lower (c : Fin n) (r : Fin (n+1)) : ℕ := min (r.val+1) n * leftWidth c
def Upper (c : Fin n) (r : Fin (n+1)) : ℕ := n * leftWidth c + (r.val-1) * rightWidth c

def Bounds (c : Fin n) (e : Fin (n+1) ↪o Fin (n*n+1)) : Prop :=
  ∀ r, Lower c r ≤ (e r).val - r.val ∧ (e r).val - r.val ≤ Upper c r

noncomputable def place (e : Fin (n+1) ↪o Fin (n*n+1)) (a : Cell n c) : Fin (n*n+1) :=
  if h : a.col = c then e a.row
  else (offSlots e).orderEmbOfFin (card_offSlots e) ⟨offIndex a, offIndex_lt_total a h⟩

theorem place_marked (e : Fin (n+1) ↪o Fin (n*n+1)) (r : Fin (n+1)) :
    place e (marked (c := c) r) = e r := by simp [place, marked]

theorem place_off_before (e : Fin (n+1) ↪o Fin (n*n+1)) (a : Cell n c)
    (h : a.col ≠ c) (r : Fin (n+1)) :
    place e a < e r ↔ offIndex a < (e r).val - r.val := by
  have ha := off_before_iff e r ⟨offIndex a, offIndex_lt_total a h⟩
  rw [place, dite_eq_right h, ha]
  exact Nat.lt_sub_iff_add_lt.symm

theorem place_marked_before_off (e : Fin (n+1) ↪o Fin (n*n+1)) (a : Cell n c)
    (h : a.col ≠ c) (r : Fin (n+1)) :
    e r < place e a ↔ (e r).val - r.val ≤ offIndex a := by
  have he : place e a ≠ e r := by
    have hmem : place e a ∈ offSlots e := by simp [place,h]
    have hn := Finset.mem_compl.mp hmem
    intro he
    rw [he] at hn
    exact hn (Finset.mem_image.mpr ⟨r, Finset.mem_univ _,rfl⟩)
  rw [← not_lt, ← place_off_before e a h r]
  exact (not_lt_iff_eq_or_lt.trans (or_iff_right he)).symm

theorem placed_of_bounds (e : Fin (n+1) ↪o Fin (n*n+1)) (h : Bounds c e) :
    ∃ P : Placed n c, (∀ a, P.pos a = (place e a).val) ∧
      (∀ a, P.value a = valueIndex a) := by
  have left (a : Cell n c) (ha : a.col < c) (r : Fin (n+1)) (hr : a.row ≤ r) :
      place e a < e r := by
    rw [place_off_before e a (ne_of_lt ha) r]
    apply (offIndex_left_bound a ha).trans_le
    have har : a.row.val + 1 ≤ n := by
      have := a.row.isLt
      by_contra hn
      exact ha.ne (a.last_col (by omega))
    exact (Nat.mul_le_mul_right _ (le_min (Nat.succ_le_succ hr) har)).trans (h r).1
  have right (a : Cell n c) (ha : c < a.col) (r : Fin (n+1)) (hr : r.val ≤ a.row.val+1) :
      e r < place e a := by
    rw [place_marked_before_off e a (ne_of_gt ha) r]
    apply (h r).2.trans
    unfold Upper
    rw [offIndex_right a ha]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans (Nat.le_add_right _ _)
  have coord (a b : Cell n c) (hr : a.row ≤ b.row) (hc : a.col ≤ b.col) (hne : a ≠ b) :
      place e a < place e b := by
    by_cases ham : a.col = c <;> by_cases hbm : b.col = c
    · have he : a.row < b.row := lt_of_le_of_ne hr (fun e => hne (Cell.ext_coords e (ham.trans hbm.symm)))
      rw [place, dite_eq_left ham, place, dite_eq_left hbm]
      exact e.strictMono he
    · rw [place, dite_eq_left ham]
      apply right b (lt_of_le_of_ne (by simpa [ham] using hc) (Ne.symm hbm)) a.row
      exact (show a.row.val ≤ b.row.val from hr).trans (Nat.le_succ _)
    · rw [show place e b = e b.row by simp [place,hbm]]
      exact left a (lt_of_le_of_ne (by simpa [hbm] using hc) ham) b.row hr
    · have hh := offIndex_lt_of_coord ham hbm hr hc hne
      rw [place, dite_eq_right ham, place, dite_eq_right hbm]
      exact ((offSlots e).orderEmbOfFin (card_offSlots e)).strictMono hh
  refine ⟨⟨fun a => (place e a).val,valueIndex,coord,valueIndex_lt,?_⟩, fun _ => rfl, fun _ => rfl⟩
  · intro a ha r hr
    change place e (marked r) < place e a
    rw [place_marked]
    exact right a ha r (by omega)


theorem valueIndex_inj : Function.Injective (valueIndex (n := n) (c := c)) := by
  intro a b h
  by_contra hn
  rcases lt_trichotomy a.col b.col with l | l | l
  · have hh := (valueIndex_lt b a).mpr (Or.inl l)
    exact hh.ne h.symm
  · rcases lt_trichotomy a.row b.row with r | r | r
    · exact ((valueIndex_lt a b).mpr (Or.inr ⟨l,r⟩)).ne h
    · exact hn (Cell.ext_coords r l)
    · exact ((valueIndex_lt b a).mpr (Or.inr ⟨l.symm,r⟩)).ne h.symm
  · exact ((valueIndex_lt a b).mpr (Or.inl l)).ne h

theorem offIndex_inj_on {a b : Cell n c} (ha : a.col ≠ c) (hb : b.col ≠ c)
    (he : offIndex a = offIndex b) : a = b := by
  have ra : a.row.val+1 ≤ n := by
    have := a.row.isLt
    by_contra hn
    exact ha (a.last_col (by omega))
  have rb : b.row.val+1 ≤ n := by
    have := b.row.isLt
    by_contra hn
    exact hb (b.last_col (by omega))
  have ltr (x y : Cell n c) (hx : x.col < c) (hy : c < y.col) (hr : x.row.val+1 ≤ n) :
      offIndex x < offIndex y := by
    rw [offIndex_right y hy]
    exact (offIndex_left_bound x hx).trans_le ((Nat.mul_le_mul_right _ hr).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  rcases lt_or_gt_of_ne ha with hal | har <;> rcases lt_or_gt_of_ne hb with hbl | hbr
  · have aux (x y : Cell n c) (hx : x.col < c) (hy : y.col < c)
        (hr : x.row.val < y.row.val) : offIndex x < offIndex y := by
      rw [offIndex_left y hy]
      exact (offIndex_left_bound x hx).trans_le ((Nat.mul_le_mul_right _
        (show x.row.val+1 ≤ y.row.val from hr)).trans (Nat.le_add_right _ _))
    apply Cell.ext_coords
    · exact le_antisymm (le_of_not_gt (fun h => (aux b a hbl hal h).ne he.symm))
        (le_of_not_gt (fun h => (aux a b hal hbl h).ne he))
    · have hrow : a.row = b.row := le_antisymm
        (le_of_not_gt (fun h => (aux b a hbl hal h).ne he.symm))
        (le_of_not_gt (fun h => (aux a b hal hbl h).ne he))
      rw [offIndex_left a hal,offIndex_left b hbl,hrow] at he
      exact Fin.ext (by omega)
  · exact ((ltr a b hal hbr ra).ne he).elim
  · exact ((ltr b a hbl har rb).ne he.symm).elim
  · have aux (x y : Cell n c) (hx : c < x.col) (hy : c < y.col)
        (hr : x.row.val < y.row.val) : offIndex x < offIndex y := by
      rw [offIndex_right y hy]
      exact (offIndex_right_bound x hx).trans_le ((Nat.add_le_add_left (Nat.mul_le_mul_right _
        (show x.row.val+1 ≤ y.row.val from hr)) _).trans (Nat.le_add_right _ _))
    have hrow : a.row = b.row := le_antisymm
      (le_of_not_gt (fun h => (aux b a hbr har h).ne he.symm))
      (le_of_not_gt (fun h => (aux a b har hbr h).ne he))
    rw [offIndex_right a har,offIndex_right b hbr,hrow] at he
    have hca : c.val < a.col.val := har
    have hcb : c.val < b.col.val := hbr
    exact Cell.ext_coords hrow (Fin.ext (by omega))

theorem place_inj (e : Fin (n+1) ↪o Fin (n*n+1)) :
    Function.Injective (place (c := c) e) := by
  intro a b h
  by_cases ha : a.col = c <;> by_cases hb : b.col = c
  · rw [place, dite_eq_left ha, place, dite_eq_left hb] at h
    exact Cell.ext_coords (e.injective h) (ha.trans hb.symm)
  · have hm : place e b ∈ offSlots e := by simp [place,hb]
    rw [← h, place, dite_eq_left ha] at hm
    exact ((Finset.mem_compl.mp hm) (Finset.mem_image.mpr ⟨a.row,Finset.mem_univ _,rfl⟩)).elim
  · have hm : place e a ∈ offSlots e := by simp [place,ha]
    rw [h, place, dite_eq_left hb] at hm
    exact ((Finset.mem_compl.mp hm) (Finset.mem_image.mpr ⟨b.row,Finset.mem_univ _,rfl⟩)).elim
  · rw [place, dite_eq_right ha, place, dite_eq_right hb] at h
    have hh := ((offSlots e).orderEmbOfFin (card_offSlots e)).injective h
    exact offIndex_inj_on ha hb (congrArg Fin.val hh)

def cellsEquiv (n : ℕ) (c : Fin n) : Cell n c ≃ (Fin n × Fin n) ⊕ Unit where
  toFun x := if h : x.row.val < n then .inl (⟨x.row.val,h⟩,x.col) else .inr ()
  invFun x := match x with
    | .inl ⟨r,b⟩ => ⟨Fin.castSucc r,b,by intro h; exact (r.isLt.ne h).elim⟩
    | .inr _ => marked (Fin.last n)
  left_inv x := by
    by_cases h : x.row.val < n
    · simp only [dite_eq_left h]
      exact Cell.ext_coords (Fin.ext rfl) rfl
    · simp only [dite_eq_right h]
      have he : x.row.val = n := by have := x.row.isLt; omega
      exact Cell.ext_coords (Fin.ext he.symm) (x.last_col he).symm
  right_inv x := by
    rcases x with ⟨r,b⟩ | _
    · simp only [Fin.val_castSucc, dite_eq_left r.isLt, Fin.eta]
    · simp [marked]

instance cellFintype (n : ℕ) (c : Fin n) : Fintype (Cell n c) :=
  Fintype.ofEquiv _ (cellsEquiv n c).symm

theorem card_cells (n : ℕ) (c : Fin n) : Fintype.card (Cell n c) = n*n+1 := by
  rw [Fintype.card_congr (cellsEquiv n c)]
  simp

open Function

/-- Exact, oriented interpretation of the original set of marked positions. -/
def UniqueAt (e : Fin (n+1) ↪o Fin (n*n+1)) : Prop :=
  ∃ π : Equiv.Perm (Fin (n*n+1)),
    StrictMono (π ∘ e) ∧
    (∀ f : Fin (n+1) ↪o Fin (n*n+1), StrictMono (π ∘ f) → f = e) ∧
    ¬∃ f : Fin (n+1) ↪o Fin (n*n+1), StrictAnti (π ∘ f)

theorem realize_bounds (e : Fin (n+1) ↪o Fin (n*n+1)) (h : Bounds c e) :
    UniqueAt e := by
  classical
  obtain ⟨P, hp, hv⟩ := placed_of_bounds e h
  let ep : Cell n c ≃ Fin (n*n+1) := Equiv.ofBijective (place e)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨place_inj e, by simp [card_cells]⟩)
  let vals : Finset ℕ := Finset.univ.image (valueIndex (c := c))
  have hvc : vals.card = n*n+1 := by
    rw [Finset.card_image_of_injective _ valueIndex_inj,Finset.card_univ,card_cells]
  let ev0 : Cell n c ≃ vals := Equiv.ofBijective
    (fun a => ⟨valueIndex a, Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun _ _ h => valueIndex_inj (congrArg Subtype.val h), by
      intro i
      obtain ⟨a,_,he⟩ := Finset.mem_image.mp i.property
      exact ⟨a,Subtype.ext he⟩⟩
  let ev := ev0.trans (vals.orderIsoOfFin hvc).symm.toEquiv
  let π := ep.symm.trans ev
  have epv (a : Cell n c) : (ep a).val = P.pos a := (hp a).symm
  have evv (a b : Cell n c) : ev a < ev b ↔ P.value a < P.value b := by
    change (vals.orderIsoOfFin hvc).symm (ev0 a) < (vals.orderIsoOfFin hvc).symm (ev0 b) ↔ _
    rw [OrderIso.lt_iff_lt, hv, hv]
    rfl
  have hm (r : Fin (n+1)) : ep (marked r) = e r := place_marked e r
  have hπ (a : Cell n c) : π (ep a) = ev a := by simp [π]
  refine ⟨π, ?_, ?_, ?_⟩
  · intro i j h
    change π (e i) < π (e j)
    rw [← hm i, ← hm j, hπ, hπ, evv]
    exact P.marked_increasing.2 h
  · intro f hf
    let g (i : Fin (n+1)) : Cell n c := ep.symm (f i)
    have hg (i) : ep (g i) = f i := ep.apply_symm_apply _
    have gp : StrictMono (P.pos ∘ g) := by
      intro i j hij
      change P.pos (g i) < P.pos (g j)
      rw [← epv,← epv,hg,hg]
      exact f.strictMono hij
    have gv : StrictMono (P.value ∘ g) := by
      intro i j hij
      change P.value (g i) < P.value (g j)
      rw [← evv,← hπ,← hπ,hg,hg]
      exact hf hij
    have he := P.unique_increasing g gp gv
    apply RelEmbedding.ext
    intro i
    rw [← hg i, he, hm]
  · rintro ⟨f,hf⟩
    let g (i : Fin (n+1)) : Cell n c := ep.symm (f i)
    have hg (i) : ep (g i) = f i := ep.apply_symm_apply _
    apply P.no_decreasing g
    · intro i j hij
      change P.pos (g i) < P.pos (g j)
      rw [← epv,← epv,hg,hg]
      exact f.strictMono hij
    · intro i j hij
      change P.value (g j) < P.value (g i)
      rw [← evv,← hπ,← hπ,hg,hg]
      exact hf hij

#print axioms realize_bounds

end KiwiLean.Wave45_3
