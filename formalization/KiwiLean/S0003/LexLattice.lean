import KiwiLean.S0003.CubeFaces
import KiwiLean.S0003.ArrangementRepresentatives
import Mathlib.Algebra.Order.Group.PiLex
import Mathlib.Data.Int.Interval

/-! Integer coordinates, lexicographic priority, and exact count
in the open cube. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

abbrev Label (d : ℕ) := Lex (Fin d → ℤ)

variable {d : ℕ} {c L : ℝ}

def site (c : ℝ) (i : Label d) : Coord d := fun k => c * i k

def earlier (d : ℕ) (c : ℝ) : Set (Coord d) := site c '' Iio 0

def labels (d : ℕ) (c L : ℝ) : Finset (Label d) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Ico (1:ℤ) ⌈L/c⌉)).map toLex.toEmbedding

def grid (d : ℕ) (c L : ℝ) : Set (Coord d) := site c '' (↑(labels d c L) : Set (Label d))

def sideCount (c L : ℝ) : ℝ := (⌈L/c⌉ : ℝ)-1

lemma site_sub (c : ℝ) (i j : Label d) : site c (i-j) = site c i - site c j := by
  ext k
  change c * ((i k - j k : ℤ) : ℝ) = c * (i k : ℝ) - c * (j k : ℝ)
  rw [Int.cast_sub,mul_sub]

lemma site_add (c : ℝ) (i j : Label d) : site c (i+j) = site c i + site c j := by
  ext k
  change c * ((i k + j k : ℤ) : ℝ) = c * (i k : ℝ) + c * (j k : ℝ)
  rw [Int.cast_add,mul_add]

lemma mem_labels (p : 0 < c) {i : Label d} :
    i ∈ labels d c L ↔ site c i ∈ cube d L := by
  rw [mem_cube,labels,Finset.mem_map_equiv]
  rw [Fintype.mem_piFinset]
  apply forall_congr'
  intro k
  change i k ∈ Finset.Ico (1:ℤ) ⌈L/c⌉ ↔ 0 < c*(i k:ℝ) ∧ c*(i k:ℝ) < L
  rw [Finset.mem_Ico,Int.lt_ceil,lt_div_iff₀ p,mul_comm (i k:ℝ),mul_pos_iff_of_pos_left p,
    Int.cast_pos]
  exact and_congr_left' (by omega)

lemma labels_nonempty (p : 0 < c) (l : c < L) : (labels d c L).Nonempty := by
  refine ⟨toLex (fun _ => 1),(mem_labels p).mpr (mem_cube.mpr fun i => ?_)⟩
  change 0 < c * ((1:ℤ) : ℝ) ∧ c * ((1:ℤ) : ℝ) < L
  simpa using And.intro p l

lemma site_in_cube (p : 0 < c) : ∀ i ∈ labels d c L, site c i ∈ cube d L :=
  fun _ hi => (mem_labels p).mp hi

lemma earlier_subset (u : Finset (Label d)) (i : Label d) :
    (↑(before u (site c) i) : Set (Coord d)) ⊆ earlier d c := by
  intro x h
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp h
  exact ⟨j-i,sub_neg.mpr (Finset.mem_filter.mp hj).2,site_sub c j i⟩

lemma all_earlier (p : 0 < c) (i : Label d) (y : Coord d)
    (hy : y ∈ earlier d c) (h : site c i + y ∈ cube d L) :
    y ∈ before (labels d c L) (site c) i := by
  obtain ⟨j,hj,rfl⟩ := hy
  rw [←site_add,←mem_labels p] at h
  exact Finset.mem_image.mpr ⟨i+j,Finset.mem_filter.mpr ⟨h,add_lt_of_neg_right _ hj⟩,
    by rw [site_add,add_sub_cancel_left]⟩

lemma labels_card (d : ℕ) (p : 0 < c) (l : 0 < L) :
    ((labels d c L).card : ℝ) = sideCount c L ^ d := by
  have H : (1:ℤ) ≤ ⌈L/c⌉ := by
    have := Int.ceil_pos.mpr (div_pos l p)
    omega
  have E : ((Finset.Ico (1:ℤ) ⌈L/c⌉).card : ℝ) = (⌈L/c⌉ : ℝ)-1 := by
    exact_mod_cast Int.card_Ico_of_le _ _ H
  rw [labels,Finset.card_map,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Nat.cast_pow,E,sideCount]

lemma sideCount_bounds (p : 0 < c) :
    L-c ≤ c*sideCount c L ∧ c*sideCount c L ≤ L := by
  have H := (div_le_iff₀' p).mp (Int.le_ceil (L/c))
  have J := (lt_div_iff₀' p).mp (show (⌈L/c⌉ : ℝ)-1 < L/c by
    linarith [Int.ceil_lt_add_one (L/c)])
  unfold sideCount
  constructor <;> linarith

end Arrangement
end KiwiLean.S0003
