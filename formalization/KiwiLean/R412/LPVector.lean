import KiwiLean.R412.QuadraticStep
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.MinMax

/-!
# R412: rational geometry for strict homogeneous feasibility

We use a perceptron with rank-one rescalings, in the spirit of
Dunagan and Vempala. All vectors are rational. The rescaling vector
will be quantized, keeping the bit cost of its rank-one update small.
No square roots, matrix inversions or real witnesses are evaluated.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {m : ℕ}

def size (x : Point m) := dot x x

lemma size_nn (x : Point m) : 0 ≤ size x := by
  exact sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma size_coord (x : Point m) (i : Fin m) : x i ^ 2 ≤ size x := by
  rw [pow_two]
  exact single_le_sum (f := fun j => x j * x j)
    (fun j _ => mul_self_nonneg _) (mem_univ i)

lemma cauchy (x y : Point m) : dot x y ^ 2 ≤ size x * size y := by
  simpa only [dot,size,pow_two] using sum_mul_sq_le_sq_mul_sq univ x y

lemma dot_swap (x y : Point m) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm _ _

def mult (a : ℚ) (x : Point m) : Point m := fun i => a*x i

lemma dot_mult (a : ℚ) (x y : Point m) : dot (mult a x) y = a * dot x y := by
  unfold mult dot
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_assoc ..

lemma size_mult (a : ℚ) (x : Point m) : size (mult a x) = a^2*size x := by
  unfold size
  rw [dot_mult,dot_swap,dot_mult]
  ring

lemma dot_add (x y z : Point m) : dot (x+y) z = dot x z + dot y z := by
  simp [dot,add_mul,sum_add_distrib]

lemma dot_sub (x y z : Point m) : dot (x-y) z = dot x z - dot y z := by
  simp [dot,sub_mul,sum_sub_distrib]

lemma size_add (x y : Point m) : size (x+y) = size x + 2*dot x y + size y := by
  unfold size
  rw [dot_add,dot_swap x _,dot_add,dot_swap y (x+y),dot_add,dot_swap y x]
  ring

lemma size_sub (x y : Point m) : size (x-y) = size x - 2*dot x y + size y := by
  unfold size
  rw [dot_sub,dot_swap x _,dot_sub,dot_swap y (x-y),dot_sub,dot_swap y x]
  ring

lemma pairing {x y : Point m} {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : size x ≤ a^2) (hy : size y ≤ b^2) : |dot x y| ≤ a*b := by
  apply le_of_sq_le_sq _ (mul_nonneg ha hb)
  rw [sq_abs,mul_pow]
  exact (cauchy x y).trans (mul_le_mul hx hy (size_nn _) (sq_nonneg _))

/-- The transformation applied to each row, and to answers on return. -/
def shrink (w x : Point m) := x - mult (dot x w / 16) w

/-- Only used to transport a witness in the proof of completeness. -/
def transport (w u : Point m) := u + mult (dot w u / (16 - size w)) w

lemma shrink_symmetric (w x y : Point m) :
    dot (shrink w x) y = dot x (shrink w y) := by
  rw [shrink,dot_sub,dot_mult,dot_swap x (shrink w y),shrink,dot_sub,dot_mult,dot_swap y x,
    dot_swap w x,dot_swap w y]
  ring

lemma transport_inverse {w : Point m} (hw : size w ≤ 9) (u : Point m) :
    shrink w (transport w u) = u := by
  have hn : 0 < 16 - size w := by linarith
  have he : dot (transport w u) w / 16 = dot w u / (16 - size w) := by
    rw [transport,dot_add,dot_mult,dot_swap u w,← size]
    field_simp
    ring
  rw [shrink,he,transport,add_sub_cancel_right]

lemma size_shrink {w : Point m} (hw : size w ≤ 9) (x : Point m) :
    size (shrink w x) ≤ size x - dot x w ^ 2 / 16 := by
  rw [shrink,size_sub,size_mult,dot_swap x _,dot_mult,dot_swap w x]
  nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg (dot x w)),sq_nonneg (dot x w)]

lemma shrink_le {w : Point m} (hw : size w ≤ 9) (x : Point m) :
    size (shrink w x) ≤ size x :=
  (size_shrink hw x).trans (sub_le_self _ (by positivity))

lemma size_transport {w : Point m} (hw : size w ≤ 9) (u : Point m) :
    size (transport w u) ≤ size u + dot w u ^ 2 := by
  let c := dot w u / (16 - size w)
  have he : dot w u = c * (16 - size w) := (div_mul_cancel₀ _ (by linarith : 16-size w ≠ 0)).symm
  change size (u + mult c w) ≤ _
  rw [size_add,dot_swap u _,dot_mult,size_mult,he]
  have hc : (32 - size w) ≤ (16-size w)^2 := by nlinarith [size_nn w]
  nlinarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg c)]

#print axioms transport_inverse
#print axioms size_transport
end KiwiLean.R412.Adaptive.Rescale
