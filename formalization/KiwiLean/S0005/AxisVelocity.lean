import KiwiLean.S0005.AxisRay
import KiwiLean.S0005.AxisStein

/-! # The mean radial derivative is the integrated Laplacian times the scale -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open Finset MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

variable {d : ℕ}

theorem first_split (e : Space d) (i : Mode) (v z : Space d) :
    first e i v z = ∑ j, (v j:ℂ) * first e i (basis j) z := by
  have p : ∑ j, (v j:ℂ) * proj (basis j) z = proj v z := by
    exact_mod_cast (show ∑ j, v j * proj (basis j) z = proj v z by
      simp only [proj,inner_basis,← mul_div_assoc,← Finset.sum_div,dot])
  have t : ∑ j, (v j:ℂ) * tangent e (basis j) z = tangent e v z := by
    have a (j : Fin d) : (v j:ℂ) * tangent e (basis j) z =
        ((e j * v j:ℝ):ℂ) - proj e z * ((v j:ℂ) * proj (basis j) z) := by
      simp only [tangent,basis_inner,Complex.ofReal_sub,Complex.ofReal_mul]
      ring
    simp_rw [a,sum_sub_distrib,← mul_sum,p,← Complex.ofReal_sum,dot]
    rw [tangent,Complex.ofReal_sub,Complex.ofReal_mul]
  have l (j : Fin d) : (v j:ℂ) * linear e i (basis j) z =
      (order i:ℂ) * ((v j:ℂ) * proj (basis j) z) +
        ((i.k:ℂ)*Complex.I)*((v j:ℂ)*tangent e (basis j) z) := by
    unfold linear
    ring
  unfold first
  simp_rw [mul_left_comm (↑(v _) : ℂ) (_ * _) (linear _ _ _ _),← mul_sum,l,
    sum_add_distrib,← mul_sum,p,t]
  rfl

theorem grow_velocity (z e : Space d) (i : Mode) :
    Growth (fun r v => first e i v (ray z r v)) := by
  conv => enter [1,r,v]; rw [first_split]
  generalize (univ : Finset (Fin d)) = S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Growth.const _
  | @insert j S h ih =>
    simp only [sum_insert h]
    exact ((grow_coord j).mul (grow_first z e (basis j) i)).add ih

theorem off_center (hd : 2 ≤ d) (z : Space d) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ v ∂normal d, ray z r v ≠ 0 := by
  let j : Fin d := ⟨0,by omega⟩
  filter_upwards [no_atom j (-z j/r)] with v h
  intro e
  have eq := congrArg (fun w : Space d => w j) e
  simp [ray] at eq
  apply h
  rw [eq_div_iff hr.ne']
  linarith

theorem mean_derivative (hd : 2 ≤ d) {e : Space d} (he : ‖e‖ = 1)
    (z : Space d) (i : Mode) {r : ℝ} (hr : 0 < r) :
    (∫ v, first e i v (ray z r v) ∂normal d) =
      (2*r:ℂ) * ∫ v, drift e i (ray z r v) ∂normal d := by
  have a (j : Fin d) := (grow_first z e (basis j) i).integrable hr.le
  have b (j : Fin d) := (grow_second z e (basis j) i).integrable hr.le
  have c (j : Fin d) := ((grow_coord j).mul (grow_first z e (basis j) i)).integrable hr.le
  have s (j : Fin d) := stein hd j e z i hr (a j) (b j) (c j)
  conv_lhs => arg 2; ext v; rw [first_split]
  rw [integral_finsetSum _ (fun j _ => c j)]
  simp_rw [ray,s]
  unfold ray at b
  rw [← mul_sum,← integral_finsetSum _ (fun j _ => b j)]
  have l : ∀ᵐ v ∂normal d, ∑ j, second e i (basis j) (z + r • v) =
      2 * drift e i (z + r • v) :=
    (off_center hd z hr).mono fun _ hv => laplace i he hv
  rw [integral_congr_ae l,integral_const_mul]
  ring

#print axioms mean_derivative
end KiwiLean.S0005.Axis.Polar
