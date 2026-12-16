import KiwiLean.R398.CardyGridWeights

/-!
# Continuous lattice interpolation and its cellwise gradient

The finite hat sum is continuous on the whole plane. On a face
whose three vertices belong to the domain, it has the stated affine
formula and an explicit real-linear derivative in the open cell.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site}

def interp (dom : Domain V) (P : Site → ℂ) (z : ℂ) : ℂ :=
  ∑ x ∈ dom.1.toFinset, ↑(hat x z) * P x

theorem interp_cont (dom : Domain V) (P : Site → ℂ) : Continuous (interp dom P) :=
  continuous_finsetSum _ (fun x _ => (Complex.continuous_ofReal.comp (hat_cont x)).mul
    continuous_const)

namespace Face

def Internal (f : Face) (V : Set Site) : Prop :=
  f.p ∈ V ∧ f.eastEnd ∈ V ∧ f.northEnd ∈ V

def gradient (f : Face) (P : Site → ℂ) : ℂ →L[ℝ] ℂ :=
  (f.σ • X).smulRight (P f.eastEnd-P f.p) + (f.σ • Y).smulRight (P f.northEnd-P f.p)

variable {f : Face} {z : ℂ}

theorem barycentric (dom : Domain V) (P : Site → ℂ) (inside : f.Internal V) (h : f.Closed z) :
    interp dom P z = ↑(1-f.u z-f.v z:ℝ)*P f.p +
      ↑(f.u z)*P f.eastEnd + ↑(f.v z)*P f.northEnd := by
  let S : Finset Site := {f.p,f.eastEnd,f.northEnd}
  have sub : S ⊆ dom.1.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact inside.1
    · exact inside.2.1
    · exact inside.2.2
  have vanish (x : Site) (_ : x ∈ dom.1.toFinset) (off : x ∉ S) : ↑(hat x z) * P x = 0 := by
    have zero : hat x z = 0 := by
      by_contra ne
      apply off
      simpa only [S,Finset.mem_insert,Finset.mem_singleton] using of_weight h ne
    rw [zero,Complex.ofReal_zero,zero_mul]
  obtain ⟨a,b,c⟩ := f.distinct
  rw [interp,← Finset.sum_subset sub vanish]
  simp [S,a,b,c,weight₀ h,weight₁ h,weight₂ h,add_assoc]

theorem gradient_at (f : Face) (P : Site → ℂ) (z : ℂ) :
    f.gradient P (z-center f.p) =
      ↑(f.u z) * (P f.eastEnd-P f.p) + ↑(f.v z) * (P f.northEnd-P f.p) := by
  simp only [gradient,add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,Complex.real_smul,smul_eq_mul,f.coord₁,f.coord₂]

theorem affine (dom : Domain V) (P : Site → ℂ) (inside : f.Internal V) (h : f.Closed z) :
    interp dom P z = (P f.p-f.gradient P (center f.p)) + f.gradient P z := by
  have g := f.gradient_at P z
  rw [map_sub] at g
  rw [barycentric dom P inside h]
  push_cast
  linear_combination -g

theorem derivative (dom : Domain V) (P : Site → ℂ) (inside : f.Internal V) (h : f.Strict z) :
    HasFDerivAt (interp dom P) (f.gradient P) z := by
  apply ((f.gradient P).hasFDerivAt.const_add (P f.p-f.gradient P (center f.p))).congr_of_eventuallyEq
  filter_upwards [f.strict_open.mem_nhds h] with w hw
  exact affine dom P inside (Strict.closed hw)

theorem slope₁ (f : Face) (P : Site → ℂ) :
    f.gradient P (f.σ:ℂ) = P f.eastEnd-P f.p := by
  have x : X (f.σ:ℂ) = f.σ := by simp [X_val]
  have y : Y (f.σ:ℂ) = 0 := by simp [Y_val]
  simp [gradient,x,y,f.square]

theorem slope₂ (f : Face) (P : Site → ℂ) :
    f.gradient P ((f.σ:ℂ)*sixty) = P f.northEnd-P f.p := by
  have x : X ((f.σ:ℂ)*sixty) = 0 := by
    rw [X_val,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
    change f.σ*(1/2)-f.σ*(√3/2)/√3 = 0
    field_simp
    ring
  have y : Y ((f.σ:ℂ)*sixty) = f.σ := by
    rw [Y_val,Complex.im_ofReal_mul]
    change 2/√3*(f.σ*(√3/2)) = f.σ
    field_simp
  simp [gradient,x,y,f.square]

end Face
end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
