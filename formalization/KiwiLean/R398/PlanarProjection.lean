import KiwiLean.R404.TriangularEuclideanDisk
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.Round

/-! A planar angular net with its cosine lower bound. The dot products and
norms use the same Euclidean space as the equilateral site embedding. -/

namespace KiwiLean.R398

open Real
open scoped RealInnerProductSpace
noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitVector (θ : ℝ) : Plane := WithLp.toLp 2 ![cos θ,sin θ]
def project (θ : ℝ) (x : Plane) : ℝ := ⟪unitVector θ, x⟫

theorem project_coords (θ : ℝ) (x : Plane) :
    project θ x = cos θ * x 0 + sin θ * x 1 := by
  rw [project,PiLp.inner_apply,Fin.sum_univ_two]
  simp [unitVector, mul_comm]

@[simp] theorem project_zero (θ : ℝ) : project θ 0 = 0 := by simp [project]

theorem project_sub (θ : ℝ) (x y : Plane) :
    project θ (x-y) = project θ x - project θ y := by
  exact inner_sub_right ..

theorem project_pi (θ : ℝ) (x : Plane) : project (θ+π) x = -project θ x := by
  simp only [project_coords,cos_add_pi,sin_add_pi]
  ring

theorem project_period (θ : ℝ) (k : ℤ) (x : Plane) :
    project (θ + (k:ℝ)*(2*π)) x = project θ x := by
  simp only [project_coords,Real.cos_add_int_mul_two_pi,Real.sin_add_int_mul_two_pi]

theorem norm_unitVector (θ : ℝ) : ‖unitVector θ‖ = 1 := by
  have hs : ‖unitVector θ‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp [unitVector,cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (unitVector θ)]

theorem project_le_norm (θ : ℝ) (x : Plane) : project θ x ≤ ‖x‖ := by
  simpa only [project,norm_unitVector,one_mul] using real_inner_le_norm (unitVector θ) x

private def asComplex (x : Plane) : ℂ := ⟨x 0,x 1⟩

private theorem norm_asComplex (x : Plane) : ‖asComplex x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.normSq_apply,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
  simp [asComplex,pow_two]

private theorem project_arg (θ : ℝ) (x : Plane) :
    project θ x = ‖x‖ * cos ((asComplex x).arg - θ) := by
  rw [← norm_asComplex,cos_sub,project_coords,mul_add,← mul_assoc,← mul_assoc,
    Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]
  simp only [asComplex]
  ring

/-- Two n evenly spaced directions, represented by a cyclic index. -/
abbrev Dir (n : ℕ) := Fin (2*n)

def angle (n : ℕ) (i : Dir n) : ℝ := (π / (n:ℝ)) * (i:ℕ)
def shrink (n : ℕ) : ℝ := cos (π / (2*(n:ℝ)))

def opposite (n : ℕ) (i : Dir n) : Dir n :=
  if h : (i:ℕ) < n then ⟨(i:ℕ)+n,by omega⟩
  else ⟨(i:ℕ)-n,by have := i.isLt; omega⟩

theorem project_opposite (n : ℕ) (i : Dir n) (x : Plane) :
    project (angle n (opposite n i)) x = -project (angle n i) x := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by have := i.isLt; omega)
  unfold opposite
  split_ifs with h
  · have eq : angle n (⟨(i:ℕ)+n,by omega⟩ : Dir n) = angle n i + π := by
      change π / (n:ℝ) * ((i:ℕ)+n:ℕ) = π / (n:ℝ) * (i:ℕ) + π
      push_cast
      field_simp
    rw [eq,project_pi]
  · have eq : angle n (⟨(i:ℕ)-n,by have := i.isLt; omega⟩ : Dir n) + π = angle n i := by
      change π / (n:ℝ) * ((i:ℕ)-n:ℕ) + π = π / (n:ℝ) * (i:ℕ)
      rw [Nat.cast_sub (le_of_not_gt h)]
      field_simp
      ring
    rw [← eq,project_pi,neg_neg]

theorem shrink_ge_half {n : ℕ} (hn : 2 ≤ n) : (1:ℝ)/2 ≤ shrink n := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  rw [shrink,← cos_pi_div_three]
  apply Real.antitoneOn_cos
  · exact ⟨by positivity,div_le_self pi_pos.le (by linarith)⟩
  · exact ⟨by positivity,by linarith [Real.pi_pos]⟩
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith [Real.pi_pos]

theorem shrink_le_one (n : ℕ) : shrink n ≤ 1 := cos_le_one _

theorem one_sub_shrink_le (n : ℕ) :
    1 - shrink n ≤ π^2 / (8*(n:ℝ)^2) := by
  have ht := Real.one_sub_sq_div_two_le_cos (x := π / (2*(n:ℝ)))
  have he : (π / (2*(n:ℝ)))^2 / 2 = π^2 / (8*(n:ℝ)^2) := by ring
  unfold shrink
  linarith

/-- Every displacement has a projection at least its length times the
cosine of half the spacing of the net. -/
theorem exists_project_ge {n : ℕ} (hn : 0 < n) (x : Plane) :
    ∃ i : Dir n, shrink n * ‖x‖ ≤ project (angle n i) x := by
  let s : ℝ := π / (n:ℝ)
  let a := (asComplex x).arg
  let k := round (a/s)
  let d : ℤ := 2*(n:ℤ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hmod : 0 ≤ k % d := Int.emod_nonneg _ hd.ne'
  let i : Dir n := ⟨(k%d).toNat,(Int.toNat_lt hmod).2 (by push_cast; exact Int.emod_lt_of_pos k hd)⟩
  refine ⟨i,?_⟩
  have hm : ((i:ℕ):ℝ) = ((k%d : ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg hmod
  have hcast : ((k%d : ℤ):ℝ) + (2*(n:ℝ))*((k/d : ℤ):ℝ) = (k:ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv k d
  have hper : angle n i + ((k/d : ℤ):ℝ)*(2*π) = s * (k:ℝ) := by
    calc
      _ = s * (((k%d : ℤ):ℝ) + (2*(n:ℝ))*((k/d : ℤ):ℝ)) := by
        change s * ((i:ℕ):ℝ) + _ = _
        rw [hm]
        dsimp [s]
        field_simp
      _ = _ := by rw [hcast]
  have hnear : |a - s*(k:ℝ)| ≤ π / (2*(n:ℝ)) := by
    have he : a - s*(k:ℝ) = s * (a/s-(k:ℝ)) := by field_simp
    rw [he,abs_mul,abs_of_pos hs]
    calc
      _ ≤ s * (1/2) := mul_le_mul_of_nonneg_left (abs_sub_round _) hs.le
      _ = _ := by dsimp [s]; ring
  have hπ : π / (2*(n:ℝ)) ≤ π := by
    apply div_le_self pi_pos.le
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hcos : shrink n ≤ cos (a - s*(k:ℝ)) := by
    rw [← Real.cos_abs]
    exact Real.antitoneOn_cos ⟨abs_nonneg _,hnear.trans hπ⟩
      ⟨by positivity,hπ⟩ hnear
  rw [← project_period (angle n i) (k/d),hper,project_arg]
  simpa only [mul_comm (shrink n)] using mul_le_mul_of_nonneg_left hcos (norm_nonneg x)

end
end KiwiLean.R398
