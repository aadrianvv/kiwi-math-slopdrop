import KiwiLean.P5e.OrderedLimit
import KiwiLean.P5e.SegmentScale
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Cast.Field

/-! Quantise the origin and displacement of a segment on the same
integer grid. No countability assumption on random witnesses. -/
namespace KiwiLean.P5e
open Finset
noncomputable section

abbrev Code := (ℤ × ℤ) × (ℤ × ℤ)
def axis (m : ℕ) := Icc (-((m:ℤ)^8)) ((m:ℤ)^8)
def grid (m : ℕ) := (axis m ×ˢ axis m) ×ˢ (axis m ×ˢ axis m)

def rounded (m : ℕ) (x : ℝ) : ℤ := ⌊x * (m:ℝ)^7⌋
def decode (m : ℕ) (i : ℤ) : ℝ := (i:ℝ)/(m:ℝ)^7
def encode (m : ℕ) (p d : Plane) : Code :=
  ((rounded m p.1,rounded m p.2),(rounded m d.1,rounded m d.2))

def center (m : ℕ) (w : Code) (j : ℕ) : Plane :=
  (decode m w.1.1 + ((j:ℝ)/(m:ℝ)^4)*decode m w.2.1,
   decode m w.1.2 + ((j:ℝ)/(m:ℝ)^4)*decode m w.2.2)

def InBox (m : ℕ) (p d : Plane) : Prop :=
  |p.1| ≤ m ∧ |p.2| ≤ m ∧ |d.1| ≤ m ∧ |d.2| ≤ m ∧ 1/(m:ℝ) ≤ d.1

def Approx (X : ℝ → Plane) (p d : Plane) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ t : ℕ → ℝ,
    (∀ j ≤ k, 0 ≤ t j) ∧ (∀ j < k, t j < t (j+1)) ∧ t k ≤ 1 ∧
    ∀ j ≤ k, |(X (t j)).1 - (p.1 + ((j:ℝ)/k)*d.1)| ≤ ε ∧
      |(X (t j)).2 - (p.2 + ((j:ℝ)/k)*d.2)| ≤ ε

def Tracks (X : ℝ → Plane) (p d : Plane) : Prop :=
  ∀ k : ℕ, 0 < k → ∀ ε : ℝ, 0 < ε → Approx X p d k ε

theorem grid_card (m : ℕ) : ((grid m).card:ℝ) = (2*(m:ℝ)^8+1)^4 := by
  have hh : (axis m).card = 2*m^8+1 := by
    rw [axis,Int.card_Icc]
    have he : (m:ℤ)^8 = ((m^8:ℕ):ℤ) := by norm_cast
    rw [he]
    omega
  simp only [grid,card_product,hh,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_one]
  ring

variable {m : ℕ} {x : ℝ} {p d : Plane}

theorem round_mem (hx : |x| ≤ (m:ℝ)) : rounded m x ∈ axis m := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have hl' : -((m:ℝ)^8) ≤ x*(m:ℝ)^7 := by
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ (m:ℝ)^7 by positivity)]
  have hu' : x*(m:ℝ)^7 ≤ (m:ℝ)^8 := by
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ (m:ℝ)^7 by positivity)]
  rw [axis,rounded,mem_Icc,Int.le_floor]
  refine ⟨by simpa using hl',?_⟩
  have hh := (Int.floor_le (x*(m:ℝ)^7)).trans hu'
  exact_mod_cast hh

theorem encode_mem (h : InBox m p d) : encode m p d ∈ grid m :=
  mem_product.mpr ⟨mem_product.mpr ⟨round_mem h.1,round_mem h.2.1⟩,
    mem_product.mpr ⟨round_mem h.2.2.1,round_mem h.2.2.2.1⟩⟩

theorem round_error (hm : 0 < m) (x : ℝ) :
    0 ≤ x - decode m (rounded m x) ∧ x - decode m (rounded m x) ≤ 1/(m:ℝ)^7 := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [decode,rounded,sub_nonneg,div_le_iff₀ (by positivity)]
  refine ⟨Int.floor_le _,?_⟩
  rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity),add_comm]
  exact (Int.lt_floor_add_one _).le

theorem mesh_margin (hm : 10 ≤ m) :
    1/(m:ℝ)^7 + 3/(m:ℝ)^2 ≤ 1/(m:ℝ) := by
  have hp : (10:ℝ) ≤ m := by exact_mod_cast hm
  have hu : (1:ℝ) ≤ m := by linarith
  have h₁ : 1/(m:ℝ)^7 ≤ 1/(m:ℝ)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hu (by decide))
  have h₂ : 1/(m:ℝ)^2 + 3/(m:ℝ)^2 ≤ 1/(m:ℝ) := by
    field_simp
    linarith
  exact (add_le_add h₁ le_rfl).trans h₂

theorem encode_separated (hm : 10 ≤ m) (h : InBox m p d) :
    Separated (cell m) (m^4) (center m (encode m p d)) := by
  intro j _
  have hp : 0 < m := by omega
  have hu := (round_error hp d.1).2
  have hh : 3/(m:ℝ)^2 ≤ decode m (rounded m d.1) := by
    linarith only [hu,h.2.2.2.2,mesh_margin hm]
  let C := center m (encode m p d)
  have he : (C (j+1)).1 - (C j).1 = decode m (rounded m d.1)/(m:ℝ)^4 := by
    simp only [C,center,encode,Nat.cast_add,Nat.cast_one]
    ring
  have hd : 3/(m:ℝ)^6 ≤ (C (j+1)).1 - (C j).1 := by
    rw [he,show (3:ℝ)/(m:ℝ)^6 = 3/(m:ℝ)^2/(m:ℝ)^4 by field_simp]
    exact div_le_div_of_nonneg_right hh (by positivity)
  have hs := pow_le_pow_left₀ (by positivity) hd 2
  rw [show (3/(m:ℝ)^6)^2 = 9*cell m by unfold cell; ring] at hs
  change _ ≤ ((C j).1-(C (j+1)).1)^2 + ((C j).2-(C (j+1)).2)^2
  linarith only [hs,sq_nonneg ((C j).2-(C (j+1)).2)]

theorem pixel_error {u z p d : ℝ} (hm : 0 < m) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hz : |z-(p+u*d)| ≤ 1/(m:ℝ)^7) :
    |z-(decode m (rounded m p)+u*decode m (rounded m d))| ≤ 3/(m:ℝ)^7 := by
  have h₁ := round_error hm p
  have h₂ := round_error hm d
  have ht := mul_nonneg hu h₂.1
  have hh := (mul_le_of_le_one_left h₂.1 hu').trans h₂.2
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  rw [abs_le,show 3/(m:ℝ)^7 = 3*(1/(m:ℝ)^7) by ring]
  constructor <;> linarith only [h₁.1,h₁.2,ht,hh,hl,hr,show 0 ≤ 1/(m:ℝ)^7 by positivity]

theorem Approx.grid_hit {X : ℝ → Plane} (ht : Approx X p d (m^4) (1/(m:ℝ)^7)) (hm : 10 ≤ m) :
    OrderedOpen (cell m) (m^4) (center m (encode m p d)) X := by
  have hp : 0 < m := by omega
  obtain ⟨t,hl,hs,hu,he⟩ := ht
  refine ⟨t,hl,hs,hu,fun j hj ↦ ?_⟩
  have hu' : (j:ℝ)/(m:ℝ)^4 ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hj) (by positivity)
  have hE := he j hj
  rw [Nat.cast_pow] at hE
  have hx := pow_le_pow_left₀ (abs_nonneg _) (pixel_error hp (by positivity) hu' hE.1) 2
  have hy := pow_le_pow_left₀ (abs_nonneg _) (pixel_error hp (by positivity) hu' hE.2) 2
  rw [sq_abs] at hx hy
  have hh : (3/(m:ℝ)^7)^2 + (3/(m:ℝ)^7)^2 < cell m := by
    have hh' : (10:ℝ) ≤ m := by exact_mod_cast hm
    unfold cell
    field_simp
    nlinarith
  exact (add_le_add hx hy).trans_lt hh

#print axioms Approx.grid_hit
#print axioms encode_separated
end
end KiwiLean.P5e