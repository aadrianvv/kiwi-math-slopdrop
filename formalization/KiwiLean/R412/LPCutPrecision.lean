import KiwiLean.R412.LPInputDen
import KiwiLean.R412.SearchBits

/-!
# R412: the bit size of a realized adaptive objective

Each path contributes one integer coordinate per occurrence. Hence a
cut has integral coordinates and absolute values at most the prescribed
cut budget. This uses only the length bound for the actual Bellman
output; there is no assumption that the guess admits a true witness.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.ExactLP
open Rescale

variable {V S : Type*} {m N A b : ℕ} {x y a : Point m}

lemma row_integral (i : Fin m) (p : List (Fin m)) :
    Fixed 1 (Adaptive.row i p) := by
  induction p with
  | nil => exact unit_clears 1 i
  | cons j p ih =>
    intro k
    simp only [Adaptive.row,sub_eq_add_neg]
    exact (ih k).add (unit_clears 1 j k).neg

lemma row_size {i : Fin m} {p : List (Fin m)} (hp : 1+p.length ≤ A) (j : Fin m) :
    Short A (Adaptive.row i p j) := by
  obtain ⟨z,hz⟩ := row_integral i p j
  have hd := denominator_of_int (by decide : 0 < 1) hz
  have hh : |Adaptive.row i p j| ≤ (A:ℚ) := by
    refine le_trans (single_le_sum (f := fun k => |Adaptive.row i p k|)
      (fun _ _ => abs_nonneg _) (mem_univ j)) ((mass_row ..).trans ?_)
    exact_mod_cast hp
  have hn := Short.combine (b := 0) (c := A) (hd.trans (by simp))
    (hh.trans (by exact_mod_cast Nat.lt_two_pow_self.le))
  simpa only [zero_add] using hn

variable [Fintype V] [DecidableEq V]

lemma selected_length (d : Coordinates V m) {vertices : List V} (hv : ∀ v, v ∈ vertices)
    (q : Probe V N) (y : Point m) :
    1 + (d.selected vertices q y).flatten.length ≤ cutBound N (Fintype.card V) := by
  refine Nat.add_le_add_left ((flatten_bound _ ?_).trans (Nat.mul_le_mul_right _ ?_)) 1
  · intro l hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    have H := (Bellman.table_spec (d.direct_link q k) hv y (q.centres k) (Fintype.card V-1)).1
    have ht := (Bellman.line_sound (d.direct_link q k) H (u := q.start) (y := y)).2
    exact ht.trans (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨q.start⟩)).le
  simpa only [Coordinates.selected,bundle,List.length_map,List.length_range] using
    (Nat.succ_le_of_lt q.level.isLt)

lemma scan_short (d : Coordinates V m) {vertices : List V} (hv : ∀ v, v ∈ vertices)
    {probes : S → Point m → List (Probe V N)} {next : S → Point m → Probe V N → S}
    {s t : S} (h : d.scan vertices probes next s y = some (a,t)) :
    ∀ j, Short (cutBound N (Fintype.card V)) (a j) := by
  obtain ⟨q,_,he⟩ := Option.map_eq_some_iff.mp h
  have ha := (Prod.mk.inj he).1
  rw [← ha]
  exact row_size (selected_length d hv q y)

def diffBits (b c : ℕ) := b+c+(b+c+1)
def targetBits (b A : ℕ) := diffBits (b+1) (8*A^2+A+(8*A^2+A))
def directionBits (b A : ℕ) := diffBits (b+1) (targetBits b A)

lemma encoded_short (hx : Encoded x (2^b)) (h : ∀ i, |x i| ≤ 2) :
    ∀ j, Short (b+1) (x j) := by
  obtain ⟨d,hd,hd',hz⟩ := hx
  intro j
  obtain ⟨z,hz⟩ := hz j
  exact Short.combine ((denominator_of_int hd hz).trans hd') (by simpa using h j)

lemma target_short (hy : ∀ i, Short (b+1) (y i)) (ha : ∀ i, Short A (a i)) :
    ∀ i, Short (targetBits b A) (target y a A i) := by
  have ht : Short (8*A^2) (shift A) := by
    have hh := (Short.nat (b := 8*A^2) (n := 8*A^2) Nat.lt_two_pow_self.le).inv
    simpa [shift,one_div] using hh
  exact fun i => (hy i).minus (ht.times (ha i))

lemma direction_short (hx : ∀ i, Short (b+1) (x i)) (hy : ∀ i, Short (targetBits b A) (y i)) :
    ∀ i, Short (directionBits b A) (direction x y i) :=
  fun i => (hx i).minus (hy i)

#print axioms scan_short
#print axioms direction_short
end KiwiLean.R412.Adaptive.ExactLP
