import KiwiLean.R412.AdaptiveSearch

/-!
# R412 §9, POLYLOG §2: a cut from a realized path test

Record one variable for each chosen edge, with repetitions. Subtract
these occurrences from the tested variable. A realized violation gives
the separation margin, and the number of occurrences gives the norm
bound; neither requires a choice rule for the paths.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Adaptive

variable {m n N : ℕ}

def unit (i : Fin m) : Point m := fun k => if i = k then 1 else 0

def row (i : Fin m) : List (Fin m) → Point m
  | [] => unit i
  | j :: p => fun k => row i p k - unit j k

def cost {α : Type*} [AddMonoid α] (w : Fin m → α) (p : List (Fin m)) := (p.map w).sum

def mass (a : Point m) := ∑ k, |a k|

theorem dot_unit (i : Fin m) (x : Point m) : dot (unit i) x = x i := by
  simp [dot,unit]

theorem dot_row (i : Fin m) (x : Point m) (p : List (Fin m)) :
    dot (row i p) x = x i - cost x p := by
  induction p with
  | nil => simp [row,dot_unit,cost]
  | cons j p ih =>
    have h : dot (row i (j :: p)) x = dot (row i p) x - dot (unit j) x := by
      simp only [dot,row,sub_mul,sum_sub_distrib]
    rw [h,ih,dot_unit]
    simp only [cost,List.map_cons,List.sum_cons]
    ring

theorem mass_unit (i : Fin m) : mass (unit i) = 1 := by
  simp [unit,mass,apply_ite abs]

theorem mass_row (i : Fin m) (p : List (Fin m)) :
    mass (row i p) ≤ 1 + p.length := by
  induction p with
  | nil => simp [row,mass_unit]
  | cons j p ih =>
    calc
      _ ≤ ∑ k, (|row i p k| + |unit j k|) := sum_le_sum fun _ _ => abs_sub _ _
      _ = mass (row i p) + mass (unit j) := sum_add_distrib
      _ ≤ _ := by rw [mass_unit,List.length_cons,Nat.cast_succ]; linarith

theorem dot_le_mass (a : Point m) : dot a a ≤ mass a ^ 2 := by
  rw [pow_two]
  conv_rhs => lhs; unfold mass
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  have hi : |a i| ≤ mass a := single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _)
      (mem_univ i)
  simpa only [← pow_two,sq_abs] using mul_le_mul_of_nonneg_left hi (abs_nonneg (a i))

theorem flatten_bound {α : Type*} (p : List (List α)) (hp : ∀ l ∈ p, l.length ≤ n) :
    p.flatten.length ≤ p.length * n := by
  induction p with
  | nil => simp
  | cons l p ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun l hl => hp l (List.mem_cons_of_mem _ hl)))
      (hp l (List.mem_cons_self ..))

def cutBound (N n : ℕ) := 1+(N+1)*n

theorem path_failure {y w : Point m} {i : Fin m} {p : List (List (Fin m))}
    (hp : p.length ≤ N+1) (hl : ∀ l ∈ p, l.length ≤ n)
    (hy : cost y p.flatten + 1/8 < y i) (hw : w i ≤ cost w p.flatten) :
    Failed (cutBound N n) y (row i p.flatten) w := by
  constructor
  · rw [dot_row]
    linarith
  · rw [dot_row]
    exact sub_nonpos.mpr hw
  · apply (dot_le_mass _).trans
    have hc : p.flatten.length ≤ (N+1)*n :=
      (flatten_bound p hl).trans (Nat.mul_le_mul_right _ hp)
    apply pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ((mass_row _ _).trans _)
    unfold cutBound
    push_cast
    exact add_le_add_right (by exact_mod_cast hc) _

end KiwiLean.R412.Adaptive
