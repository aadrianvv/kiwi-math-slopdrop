import KiwiLean.R418.ExteriorRamsey
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Finset.Max

/-! Simultaneous one-slot placements for R418 §4. Use two finite banks
of indices, one below *all* finitely many cuts, the other above all cuts.
For gap i, the source chooses low-bank markers up through i and high-bank
markers thereafter. The extreme pads are literally the same in all lists.
One automorphism per gap transports every representative at once; no global
automorphism for the independent choices of representatives is required. -/
namespace KiwiLean.R418

open Finset
variable {ι α γ : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- Finite banks of arbitrary length avoiding a finite list of exceptions,
one below every cut's left witness and the other above every right witness. -/
theorem common_extreme_banks [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι] [Fintype γ]
    (L R : γ → Set ι) (lower : ∀ y, IsLowerSet (L y)) (upper : ∀ y, IsUpperSet (R y))
    (hasLeft : ∀ y, (L y).Nonempty) (hasRight : ∀ y, (R y).Nonempty)
    (avoid : Finset ι) (w : ℕ) :
    ∃ a b : Fin w ↪o ι, (∀ j, a j ∉ avoid ∧ ∀ y, a j ∈ L y) ∧
      (∀ j, b j ∉ avoid ∧ ∀ y, b j ∈ R y) ∧ ∀ i j, a i < b j := by
  classical
  choose l hl using hasLeft
  choose r hr using hasRight
  let d : ι := Classical.choice inferInstance
  let P := insert d (avoid ∪ univ.image l ∪ univ.image r)
  have ne : P.Nonempty := ⟨d,mem_insert_self ..⟩
  let u := P.min' ne
  let v := P.max' ne
  have hlw (y : γ) : u ≤ l y := P.min'_le _ (mem_insert_of_mem
    (mem_union_left _ (mem_union_right _ (mem_image_of_mem l (mem_univ y)))))
  have hrw (y : γ) : r y ≤ v := P.le_max' _ (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem r (mem_univ y))))
  have inside {i : ι} (hi : i ∈ avoid) : i ∈ P :=
    mem_insert_of_mem (mem_union_left _ (mem_union_left _ hi))
  obtain ⟨A,hA,hcardA⟩ := (Set.Iio_infinite u).exists_subset_card_eq w
  obtain ⟨B,hB,hcardB⟩ := (Set.Ioi_infinite v).exists_subset_card_eq w
  let a := A.orderEmbOfFin hcardA
  let b := B.orderEmbOfFin hcardB
  have hlow i : a i < u := hA (A.orderEmbOfFin_mem _ i)
  have hhigh j : v < b j := hB (B.orderEmbOfFin_mem _ j)
  refine ⟨a,b,?_,?_,?_⟩
  · intro j; exact ⟨fun h => (hlow j).not_ge (P.min'_le _ (inside h)),
       fun y => lower y ((hlow j).le.trans (hlw y)) (hl y)⟩
  · intro j; exact ⟨fun h => (hhigh j).not_ge (P.le_max' _ (inside h)),
       fun y => upper y ((hrw y).trans (hhigh j).le) (hr y)⟩
  · intro i j
    have uv : u ≤ v := (P.min'_le d (mem_insert_self ..)).trans (P.le_max' d (mem_insert_self ..))
    exact ((hlow i).trans_le uv).trans (hhigh j)

/-- Make one strictly increasing list by switching once from the low bank
to the high bank. -/
def bankList {w : ℕ} (a b : Fin w ↪o ι) (sep : ∀ i j, a i < b j) (s : ℕ) : Fin w ↪o ι := by
  let f (z : Fin w) := if z.val < s then a z else b z
  have H : StrictMono f := by
    intro i j hij
    by_cases h : i.val < s
    · by_cases h' : j.val < s
      · simpa only [f,ite_eq_left h,ite_eq_left h'] using a.strictMono hij
      · simpa only [f,ite_eq_left h,ite_eq_right h'] using sep i j
    · have h' : ¬ j.val < s := by omega
      simpa only [f,ite_eq_right h,ite_eq_right h'] using b.strictMono hij
  exact OrderEmbedding.ofStrictMono f H

abbrev bankSize (h k : ℕ) := h+(k+1)+h

def bankLeft (h k : ℕ) (j : Fin h) : Fin (bankSize h k) := ⟨j.val, by unfold bankSize; omega⟩
def bankMark (h k : ℕ) (j : Fin (k+1)) : Fin (bankSize h k) := ⟨h+j.val, by unfold bankSize; omega⟩
def bankRight (h k : ℕ) (j : Fin h) : Fin (bankSize h k) := ⟨h+(k+1)+j.val, by unfold bankSize; omega⟩

/-- In a sequence indiscernible over D, the full two-bank construction
has pointwise-fixed side pads. The source markers through i are from the
first bank; every later source marker is taken from the second. -/
theorem bank_gap_placements (I : ι → α) (J : Set ι) (D : Finset α)
    (ind : OrbitIndiscernibleOn G I J D) (h k : ℕ)
    (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (ha : ∀ j, a j ∈ J) (hb : ∀ j, b j ∈ J) (i : Fin k) :
    ∃ g ∈ G, (∀ x ∈ D, g x = x) ∧
      (∀ j, g (I (a (bankLeft h k j))) = I (a (bankLeft h k j))) ∧
      (∀ j, g (I (b (bankRight h k j))) = I (b (bankRight h k j))) ∧
      ∀ j : Fin (k+1), g (I (if j.val ≤ i.val then a (bankMark h k j) else b (bankMark h k j))) =
        I (a (bankMark h k j)) := by
  let s := h+i.val+1
  let t := h+(k+1)
  have inc (v : ℕ) (j) : bankList a b sep v j ∈ J := by
    change (if j.val < v then a j else b j) ∈ J
    split <;> first | exact ha _ | exact hb _
  obtain ⟨g,hg,hD,hm⟩ := ind _ (bankList a b sep s) (bankList a b sep t) (inc s) (inc t)
  have mov (z) : g (I (if z.val < s then a z else b z)) = I (if z.val < t then a z else b z) := hm z
  refine ⟨g,hg,hD,?_,?_,?_⟩
  · intro j
    have H := mov (bankLeft h k j)
    simpa only [ite_eq_left (show (bankLeft h k j).val < s by change j.val < h+i.val+1; omega),
      ite_eq_left (show (bankLeft h k j).val < t by change j.val < h+(k+1); omega)] using H
  · intro j
    have H := mov (bankRight h k j)
    simpa only [ite_eq_right (show ¬(bankRight h k j).val < s by change ¬ h+(k+1)+j.val < h+i.val+1; omega),
      ite_eq_right (show ¬(bankRight h k j).val < t by change ¬ h+(k+1)+j.val < h+(k+1); omega)] using H
  · intro j
    have H := mov (bankMark h k j)
    have f : (bankMark h k j).val < s ↔ j.val ≤ i.val := by change h+j.val < h+i.val+1 ↔ _; omega
    have e : (bankMark h k j).val < t := by change h+j.val < h+(k+1); omega
    simpa only [f,ite_eq_left e] using H

end KiwiLean.R418
