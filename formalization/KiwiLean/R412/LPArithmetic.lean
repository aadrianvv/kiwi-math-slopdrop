import KiwiLean.R412.LPOracle

/-!
# R412: arithmetic of a complete rescaling pass

An input row on the 1/d grid is transformed onto a grid whose new
denominator is d times 16 times the square of the *fixed* rounding
denominator. In particular there is no iterated squaring of d.
The perceptron additions and the dyadic row doublings cost no
extra denominator at all.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} {m d e K : ℕ} {a b : ℚ} {x y : Point m}

def Clears (d : ℕ) (a : ℚ) := ∃ z : ℤ, a*d = z

def Fixed (d : ℕ) (x : Point m) := ∀ j, Clears d (x j)

lemma Clears.zero (d : ℕ) : Clears d 0 := ⟨0,by simp⟩

lemma Clears.add (ha : Clears d a) (hb : Clears d b) : Clears d (a+b) := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨w,hw⟩ := hb
  exact ⟨z+w,by rw [add_mul,hz,hw,Int.cast_add]⟩

lemma Clears.neg (ha : Clears d a) : Clears d (-a) := by
  obtain ⟨z,hz⟩ := ha
  exact ⟨-z,by rw [neg_mul,hz,Int.cast_neg]⟩

lemma Clears.mul (ha : Clears d a) (hb : Clears e b) : Clears (d*e) (a*b) := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨w,hw⟩ := hb
  exact ⟨z*w,by rw [Int.cast_mul,← hz,← hw,Nat.cast_mul]; ring⟩

lemma Clears.bump (ha : Clears d a) (h : d ∣ e) : Clears e a := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨z,hz⟩ := ha
  exact ⟨z*k,by rw [Nat.cast_mul,← mul_assoc,hz,Int.cast_mul,Int.cast_natCast]⟩

lemma Clears.times (ha : Clears d a) (n : ℕ) : Clears d (n*a) := by
  obtain ⟨z,hz⟩ := ha
  exact ⟨n*z,by rw [mul_assoc,hz,Int.cast_mul,Int.cast_natCast]⟩

lemma Clears.sum {g : ι → ℚ} (S : Finset ι) (h : ∀ i ∈ S, Clears d (g i)) :
    Clears d (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Clears.zero _
  | @insert i S hn ih =>
    rw [sum_insert hn]
    exact (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

lemma Fixed.pair (hx : Fixed d x) (hy : Fixed e y) : Clears (d*e) (dot x y) :=
  Clears.sum univ (fun j _ => (hx j).mul (hy j))

lemma Fixed.normal (hx : Fixed d x) (L : ℕ) : Fixed d (normalized L x) :=
  fun i => (hx i).times _

lemma Fixed.run_grid {a : ι → Point m} (ha : ∀ i, Fixed d (a i))
    (order : List ι) (t : ℕ) : Fixed d (run a order t).1 := by
  induction t with
  | zero => exact fun _ => Clears.zero d
  | succ t ih =>
    rw [run]
    split
    · exact ih
    · next i _ => exact fun j => (ha i j).add (ih j)

lemma rounded_grid (hK : 0 < K) (x : Point m) : Fixed (grid m K) (rounded K x) := by
  intro i
  exact ⟨_,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (grid_pos m hK).ne')⟩

def stepDen (m K : ℕ) := 16 * grid m K * grid m K

lemma stepDen_pos (m : ℕ) (hK : 0 < K) : 0 < stepDen m K := by
  have := grid_pos m hK
  unfold stepDen
  positivity

lemma Fixed.shrink_grid (hx : Fixed d x) (hy : Fixed (grid m K) y) :
    Fixed (d * stepDen m K) (shrink y x) := by
  have hdiv : Clears 16 (1/16) := ⟨1,by norm_num⟩
  have hp := hx.pair hy
  intro i
  rw [shrink,Pi.sub_apply,sub_eq_add_neg]
  refine ((hx i).bump (dvd_mul_right ..)).add (Clears.neg ?_)
  rw [mult,div_eq_mul_one_div,stepDen,show d * (16 * grid m K * grid m K) =
    (d * grid m K * 16) * grid m K by ring]
  exact (hp.mul hdiv).mul (hy i)

lemma Fixed.short {s t : ℕ} (hx : Fixed d x) (hd : 0 < d) (hd' : d ≤ 2^s)
    (hu : size x ≤ ((2:ℚ)^t)^2) (i : Fin m) : Short (s+t) (x i) := by
  obtain ⟨z,hz⟩ := hx i
  apply Short.combine ((ExactLP.denominator_of_int hd hz).trans hd')
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  exact (size_coord _ _).trans hu

#print axioms Fixed.run_grid
#print axioms Fixed.shrink_grid
end KiwiLean.R412.Adaptive.Rescale
