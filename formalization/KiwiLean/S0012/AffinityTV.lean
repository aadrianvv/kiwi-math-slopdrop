import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exact finite Hellinger affinity and total-variation split defect. -/
namespace KiwiLean.S0012
open Finset
open scoped BigOperators Classical
noncomputable section

variable {ι : Type*}

def hellinger (I : Finset ι) (m u : ι→ℝ) : ℝ := ∑ i∈I, Real.sqrt (m i*u i)
def tvSplit (I : Finset ι) (m u : ι→ℝ) : ℝ := (∑ i∈I, |m i-u i|)/2

theorem hellinger_nonneg (I : Finset ι) (m u : ι→ℝ) : 0≤hellinger I m u :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- The full finite Cauchy–Schwarz bound; applies also to selected subsets. -/
theorem hellinger_le_mass (I : Finset ι) (m u : ι→ℝ)
    (hm : ∀ i∈I, 0≤m i) (hu : ∀ i∈I,0≤u i) :
    hellinger I m u≤Real.sqrt ((∑ i∈I,m i)*(∑ i∈I,u i)) := by
  have H := sum_mul_sq_le_sq_mul_sq I (fun i => Real.sqrt (m i)) (fun i => Real.sqrt (u i))
  have em : (∑ i∈I, (Real.sqrt (m i))^2)=∑ i∈I,m i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hm i hi)
  have eu : (∑ i∈I, (Real.sqrt (u i))^2)=∑ i∈I,u i := Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hu i hi)
  have ea : (∑ i∈I, Real.sqrt (m i)*Real.sqrt (u i))=hellinger I m u := by
    unfold hellinger
    exact Finset.sum_congr rfl fun i hi => (Real.sqrt_mul (hm i hi) _).symm
  rw [em,eu,ea] at H
  exact Real.le_sqrt_of_sq_le H

/-- TV squared plus affinity squared is at most 1 for two probability
vectors on the same arbitrary finite support. -/
theorem tv_affinity_square (I : Finset ι) (m u : ι→ℝ)
    (hm : ∀ i∈I,0≤m i) (hu : ∀ i∈I,0≤u i)
    (hms : ∑ i∈I,m i=1) (hus : ∑ i∈I,u i=1) :
    (tvSplit I m u)^2+(hellinger I m u)^2≤1 := by
  let a := fun i => |Real.sqrt (m i)-Real.sqrt (u i)|
  let b := fun i => Real.sqrt (m i)+Real.sqrt (u i)
  have hA (i : ι) (hi : i∈I) : a i*b i=|m i-u i| := by
    unfold a b
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg (m i)) (Real.sqrt_nonneg (u i))),← abs_mul]
    congr 1
    nlinarith [Real.sq_sqrt (hm i hi),Real.sq_sqrt (hu i hi)]
  have h₁ : ∑ i∈I, a i^2 =2-2*hellinger I m u := by
    calc
      _ = ∑ i∈I, (m i+u i-2*Real.sqrt (m i*u i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold a
        rw [sq_abs,Real.sqrt_mul (hm i hi)]
        nlinarith [Real.sq_sqrt (hm i hi),Real.sq_sqrt (hu i hi)]
      _ = _ := by simp [hellinger,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hms,hus]; ring
  have h₂ : ∑ i∈I, b i^2=2+2*hellinger I m u := by
    calc
      _ = ∑ i∈I, (m i+u i+2*Real.sqrt (m i*u i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        unfold b
        rw [Real.sqrt_mul (hm i hi)]
        nlinarith [Real.sq_sqrt (hm i hi),Real.sq_sqrt (hu i hi)]
      _ = _ := by simp [hellinger,Finset.sum_add_distrib,← Finset.mul_sum,hms,hus]; ring
  have H := sum_mul_sq_le_sq_mul_sq I a b
  rw [h₁,h₂,Finset.sum_congr rfl hA] at H
  unfold tvSplit
  nlinarith

/-- At every split of TV defect at least δ, normalized local affinity is
at most sqrt(1−δ²), strictly below 1. -/
theorem affinity_defect (I : Finset ι) (m u : ι→ℝ)
    (hm : ∀ i∈I,0≤m i) (hu : ∀ i∈I,0≤u i)
    (hms : ∑ i∈I,m i=1) (hus : ∑ i∈I,u i=1)
    (δ : ℝ) (hδ : 0≤δ) (hdefect : δ≤tvSplit I m u) :
    hellinger I m u ≤Real.sqrt (1-δ^2) := by
  have h := tv_affinity_square I m u hm hu hms hus
  have H : δ^2≤(tvSplit I m u)^2 := sq_le_sq₀ hδ (hδ.trans hdefect) |>.mpr hdefect
  exact Real.le_sqrt_of_sq_le (by linarith)

#print axioms hellinger_le_mass
#print axioms tv_affinity_square
#print axioms affinity_defect
end
end KiwiLean.S0012
