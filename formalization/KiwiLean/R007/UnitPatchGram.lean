import KiwiLean.R007.ActualGaussian
import KiwiLean.R007.NoiseVariance
/-! Moving a unit block through an arbitrarily changing finite noise interval costs only
scalars: the excess left and right white-noise increments are represented by two independent
nonnegative multiples of the fixed unit block's own, unused exterior noises. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open MeasureTheory Set Real
open scoped RealInnerProductSpace

def shrink (s : ℝ) := sqrt (1-exp (-s))
def patchLoad (l r x : ℝ) : Driving := interior 1 x +
  (shrink l * exp (-x/2)) • beginNoise + (shrink r * exp (-(1-x)/2)) • endNoise 1

theorem patch_gram (l r x y : ℝ) :
    ⟪patchLoad l r x,patchLoad l r y⟫ = ⟪interior 1 x,interior 1 y⟫ +
      (1/2)*shrink l^2*exp (-(x+y)/2)+(1/2)*shrink r^2*exp (-(2-x-y)/2) := by
  have l0 (u : ℝ) : ⟪interior 1 u,beginNoise⟫ = 0 := interior_exterior 1 u false
  have r0 (u : ℝ) : ⟪interior 1 u,endNoise 1⟫ = 0 := interior_exterior 1 u true
  have l0' (u : ℝ) : ⟪beginNoise,interior 1 u⟫ = 0 := (real_inner_comm _ _).trans (l0 u)
  have r0' (u : ℝ) : ⟪endNoise 1,interior 1 u⟫ = 0 := (real_inner_comm _ _).trans (r0 u)
  have lr : ⟪beginNoise,endNoise 1⟫ = 0 := exteriors_orthogonal zero_le_one
  have rl : ⟪endNoise 1,beginNoise⟫ = 0 := (real_inner_comm _ _).trans lr
  have L : exp (-(x+y)/2) = exp (-x/2)*exp (-y/2) := by rw [←exp_add];congr 1;ring
  have R : exp (-(2-x-y)/2) = exp (-(1-x)/2)*exp (-(1-y)/2) := by rw [←exp_add];congr 1;ring
  simp only [patchLoad,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    begin_energy,end_energy,l0,r0,l0',r0',lr,rl,L,R]
  ring

theorem window_patch_gram {T s x y : ℝ} (hs : 0 ≤ s) (hT : s+1 ≤ T)
    (hx : x∈Icc 0 1) (hy : y∈Icc 0 1) :
    ⟪interior T (s+x),interior T (s+y)⟫ = ⟪patchLoad s (T-s-1) x,patchLoad s (T-s-1) y⟫ := by
  have cx : s+x∈Icc 0 T := ⟨add_nonneg hs hx.1,(add_le_add_right hx.2 s).trans hT⟩
  have cy : s+y∈Icc 0 T := ⟨add_nonneg hs hy.1,(add_le_add_right hy.2 s).trans hT⟩
  have l : shrink s^2=1-exp (-s) := Real.sq_sqrt (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hs)))
  have r : shrink (T-s-1)^2=1-exp (-(T-s-1)) := Real.sq_sqrt (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
  have L : exp (-(s+x+(s+y))/2) = exp (-s)*exp (-(x+y)/2) := by rw [←exp_add];congr 1;ring
  have R : exp (-(2*T-(s+x)-(s+y))/2) = exp (-(T-s-1))*exp (-(2-x-y)/2) := by rw [←exp_add];congr 1;ring
  rw [interior_gram T _ _ cx cy,patch_gram,interior_gram 1 _ _ hx hy,l,r,L,R,
    show s+y-(s+x)=y-x by ring]
  ring

#print axioms window_patch_gram
end KiwiLean.R007.Gaussian
