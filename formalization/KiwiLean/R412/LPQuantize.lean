import KiwiLean.R412.LPVector

/-!
# R412: the rounded rank-one direction

The denominator 8K(m+1) is fixed across all K rescaling rounds.
Rounding changes each inner product against a vector of norm ≤ 2
by at most 1/(4K). The selected row therefore shrinks by a fixed
factor, while a feasible point gains at most 1/K in squared norm.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {m K : ℕ} {u v : Point m}

def grid (m K : ℕ) := 8*K*(m+1)

def rounded (K : ℕ) (v : Point m) : Point m :=
  fun i => (⌊(grid m K:ℚ) * v i⌋:ℚ) / grid m K

lemma grid_pos (m : ℕ) (hK : 0 < K) : 0 < grid m K := by
  unfold grid
  positivity

lemma round_error (hK : 0 < K) (v : Point m) :
    size (v - rounded K v) ≤ (1/(8*(K:ℚ)))^2 := by
  let D : ℚ := grid m K
  have hd : 0 < D := Nat.cast_pos.mpr (grid_pos m hK)
  have he (i : Fin m) : ((v - rounded K v) i)^2 ≤ (1 / D)^2 := by
    change (v i - (⌊D * v i⌋:ℚ) / D)^2 ≤ _
    have hl := Int.floor_le (D * v i)
    have hu := Int.lt_floor_add_one (D * v i)
    generalize hz : ⌊D * v i⌋ = n at hl hu ⊢
    apply sq_le_sq'
    · field_simp
      linarith
    · field_simp
      linarith
  calc
    _ ≤ ∑ _ : Fin m, (1 / D)^2 := sum_le_sum fun i _ => by simpa only [pow_two] using he i
    _ = m * (1 / D)^2 := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by
      unfold D grid
      push_cast
      field_simp
      nlinarith [(Nat.cast_nonneg (α := ℚ) m)]

lemma round_bound (hK : 0 < K) : 1 / (8*(K:ℚ)) ≤ 1/8 := by
  have h : (1:ℚ) ≤ K := by exact_mod_cast hK
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma round_dot (hK : 0 < K) (v : Point m) (hu : size u ≤ 4) :
    |dot v u - dot (rounded K v) u| ≤ 1 / (8*K) * 2 := by
  rw [← dot_sub]
  exact pairing (by positivity) (by norm_num) (round_error hK v) (by norm_num; exact hu)

lemma round_small (hK : 0 < K) (hv : size v ≤ 4) : size (rounded K v) ≤ 9 := by
  have he := (abs_le.mp (round_dot hK v hv)).1
  have hh := round_error hK v
  rw [size_sub,dot_swap v _] at hh
  change _ ≤ size v - dot (rounded K v) v at he
  nlinarith [round_bound hK,show (0:ℚ) ≤ 1/(8*K) by positivity]

lemma round_far (hK : 0 < K) (hv : size v ≤ 4) (hl : 1 ≤ size v) :
    1/2 ≤ dot v (rounded K v) := by
  have he := (abs_le.mp (round_dot hK v hv)).2
  rw [dot_swap (rounded K v) v,← size] at he
  linarith [round_bound hK]

lemma round_gain (hK : 0 < K) (hv : size v ≤ 4) (hu : size u ≤ 4)
    (hp : 0 < dot v u) (ht : dot v u ≤ 1/(8*K)) :
    size (transport (rounded K v) u) ≤ size u + 1/K := by
  refine (size_transport (round_small hK hv) u).trans (add_le_add_right ?_ _)
  have he := abs_le.mp (round_dot hK v hu)
  have hl : (dot (rounded K v) u)^2 ≤ (1/(K:ℚ))^2 := by
    have hh : (1:ℚ)/K = 8*(1/(8*K)) := by ring
    exact sq_le_sq' (by linarith [he.2]) (by linarith [he.1])
  have hc : (1:ℚ)/K ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hK)
  exact hl.trans (by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) hc)

lemma round_drop (hK : 0 < K) (hv : size v ≤ 4) (hl : 1 ≤ size v) :
    size (shrink (rounded K v) v) ≤ 255/256 * size v := by
  refine (size_shrink (round_small hK hv) v).trans ?_
  nlinarith [round_far hK hv hl]

#print axioms round_gain
#print axioms round_drop
end KiwiLean.R412.Adaptive.Rescale
