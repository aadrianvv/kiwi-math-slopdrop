import KiwiLean.R411.MiddleTrig
import KiwiLean.R411.KernelEnergy

/-! # Forward and reversed recurrences for the normalized coefficients -/

noncomputable section
namespace KiwiLean.R411.Middle
open Real Spline

variable {n j : ℕ}

def weight (n k : ℕ) := coeff n k / D n k

theorem weight_pos (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : 0 < weight n k :=
  div_pos (coeff_pos hk) (by unfold D; positivity)

private def gain (n j : ℕ) := ang n (j+1) * Real.cos (ang n j) /
  (Real.sin (ang n (j+1)) * (1-((j:ℝ)/n)^2))

theorem sin_grid_pos (hj : 2*(j+1) ≤ n) : 0 < Real.sin (ang n (j+1)) := by
  have hn : 0 < n := by omega
  have h : ang n (j+1) ≤ ang n n := by unfold ang; gcongr; omega
  rw [ang_self hn] at h
  exact Real.sin_pos_of_pos_of_lt_pi (by unfold ang; positivity) (by linarith [pi_pos])

theorem ratio_half {k : ℕ} (hn : 0 < n) (hk : 2*k ≤ n) : (k:ℝ)/n ≤ 1/2 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show k*2 ≤ 1*n by omega)

private theorem gain_bound (hj : 2*(j+1) ≤ n) :
    Real.exp (0.16*((j:ℝ)/n)^2) ≤ gain n j := by
  have ht := ratio_half (show 0 < n by omega) (show 2*j ≤ n by omega)
  have hp : 0 < 1-((j:ℝ)/n)^2 := by nlinarith [show 0 ≤ (j:ℝ)/n by positivity]
  rw [gain, le_div_iff₀ (mul_pos (sin_grid_pos hj) hp), mul_comm]
  exact middle_grid_step hj

theorem forward_step (hj : 2*(j+1) ≤ n) :
    weight n j * (2/(π*n)) * ((2*j+1)/(j+1)) * Real.exp (0.16*((j:ℝ)/n)^2) ≤
      weight n (j+1) := by
  have hn : 0 < n := by omega
  have hw := weight_pos hn (show j ≤ n by omega)
  refine le_trans (mul_le_mul_of_nonneg_left (gain_bound hj) (by positivity)) ?_
  have hd : 0 < D n (j+1) := by unfold D; positivity
  have hf : 0 < D n j := by unfold D; positivity
  have hs := sin_grid_pos hj
  apply le_of_eq
  unfold weight gain
  have he := coeff_step (show j < n by omega)
  have he' : (j:ℝ) < n := by exact_mod_cast (show j < n by omega)
  have hq : 0 < (n:ℝ)^2 - j^2 := by nlinarith
  rw [show 1-((j:ℝ)/n)^2 = ((n:ℝ)^2-j^2)/n^2 by field_simp]
  field_simp
  have ea : 2*(n:ℝ)*ang n (j+1) = ((j:ℝ)+1)*π := by unfold ang; push_cast; field_simp
  calc
    _ = (2*(n:ℝ)*ang n (j+1))*(coeff n j * Real.cos (ang n j))*
        ((2*j+1)*D n (j+1)) := by ring
    _ = _ := by rw [ea, ← he, D_step (show j < n by omega)]; ring

private theorem reverse_log {y : ℝ} (hy : 0 ≤ y) (hu : y ≤ 1/8) :
    Real.exp (0.94*y) ≤ 1+y := by
  have hh := Real.exp_bound' (show 0 ≤ 0.94*y by positivity)
    (by linarith) (show 0 < 4 by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  linarith only [hh,hy,mul_le_mul_of_nonneg_right hu hy,
    mul_le_mul_of_nonneg_right hu (sq_nonneg y),mul_le_mul_of_nonneg_right hu (pow_nonneg hy 3)]

private theorem reverse_extra {h : ℕ} (hj : 2*(j+1) ≤ n) (he : h+j+1 = n) :
    Real.exp (0.47*((j:ℝ)/n)-0.47*((j:ℝ)/n)^2) ≤
      (1-((j:ℝ)/n)^2)*((n:ℝ)+h)/(2*h+1) := by
  have hn : 0 < n := by omega
  let t := (j:ℝ)/n
  have ht : t ≤ 1/2 := ratio_half hn (by omega)
  have ht' : 0 ≤ t := by unfold t; positivity
  have ha := reverse_log (y := t/2-t^2/2) (by nlinarith) (by nlinarith)
  rw [show 0.94*(t/2-t^2/2) = 0.47*t-0.47*t^2 by ring] at ha
  refine ha.trans ?_
  unfold t
  rw [div_pow]
  field_simp
  have he' : (n:ℝ) = h+j+1 := by exact_mod_cast he.symm
  rw [he']
  nlinarith [Nat.cast_nonneg (α := ℝ) j, show 0 ≤ (h:ℝ)*j by positivity]

theorem backward_step (hj : 2*(j+1) ≤ n) :
    weight n (n-j) * (2*n/π) * Real.exp (0.47*((j:ℝ)/n)-0.31*((j:ℝ)/n)^2) ≤
      weight n (n-(j+1)) := by
  let h := n-(j+1)
  have hn : 0 < n := by omega
  have hw := weight_pos hn (show n-j ≤ n by omega)
  have hx := reverse_extra hj (show h+j+1=n by unfold h; omega)
  rw [show 0.47*((j:ℝ)/n)-0.31*((j:ℝ)/n)^2 =
    0.16*((j:ℝ)/n)^2+(0.47*((j:ℝ)/n)-0.47*((j:ℝ)/n)^2) by ring,Real.exp_add]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (gain_bound hj) hx (by positivity) ((Real.exp_pos _).le.trans (gain_bound hj)))
    (by positivity)) ?_
  apply le_of_eq
  have hd : 0 < D n h := by unfold D; positivity
  have hf : 0 < D n (n-j) := by unfold D; positivity
  have hs := sin_grid_pos hj
  have he := coeff_step (show j < n by omega)
  have hq := D_step (show h < n by unfold h; omega)
  rw [show h+1=n-j by unfold h; omega] at hq
  unfold weight gain
  rw [coeff_reflect hn (show j ≤ n by omega),coeff_reflect hn (show j+1 ≤ n by omega)]
  change _ = _ / D n h
  have he' : (j:ℝ) < n := by exact_mod_cast (show j < n by omega)
  have hq' : 0 < (n:ℝ)^2 - j^2 := by nlinarith
  rw [show 1-((j:ℝ)/n)^2 = ((n:ℝ)^2-j^2)/n^2 by field_simp]
  field_simp
  have ea : 2*(n:ℝ)*ang n (j+1) = ((n:ℝ)-h)*π := by
    have hh : (n:ℝ)-h = (j:ℝ)+1 := by
      unfold h
      rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
      ring
    rw [hh]
    unfold ang
    push_cast
    field_simp
  calc
    _ = (2*(n:ℝ)*ang n (j+1))*(coeff n j * Real.cos (ang n j))*
        ((n+h)*D n h) := by ring
    _ = _ := by
      rw [ea, ← he]
      linear_combination -(π * Real.sin (ang n (j+1)) * coeff n (j+1)) * hq

#print axioms forward_step
#print axioms backward_step

end KiwiLean.R411.Middle
