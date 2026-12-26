import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # An invariant compact oval forces an interior fixed point on the simply connected component
A nonelliptic automorphism can be conjugated to a positive-slope affine
map of the upper half-plane. The minimum imaginary part forces slope one;
then the minimum real part forces translation zero. This uses only exact
survival of the original compact set, not any classification of recurrent
Fatou components, convergence of inverse derivatives, or Poincaré geometry.
-/
namespace KiwiLean.R405
open Set Function Complex
open scoped UpperHalfPlane

private theorem affine_extremum {X:Type*} [TopologicalSpace X] {K:Set X}
    (compact:IsCompact K) (hne:K.Nonempty) (φ:X→ℝ) (cont:ContinuousOn φ K)
    (F:X→X) (eq:F '' K=K) (a b:ℝ) (ha:0<a)
    (read:∀x∈K,φ (F x)=a*φ x+b) :
    ∃m:ℝ,(∃x∈K,φ x=m) ∧ m=a*m+b := by
  obtain ⟨x,hx,below⟩:=compact.exists_isMinOn hne cont
  have hx' : F x ∈ K := eq ▸ mem_image_of_mem F hx
  obtain ⟨y,hy,r⟩ : x∈F '' K := eq.symm ▸ hx
  have l:φ x≤a*φ x+b:=by rw [←read x hx];exact below hx'
  have u: a*φ x+b≤φ x := by
    calc a*φ x+b ≤ a*φ y+b := add_le_add (mul_le_mul_of_nonneg_left (below hy) ha.le) le_rfl
         _ = φ x := (read y hy).symm.trans (congrArg φ r)
  exact ⟨φ x,⟨x,hx,rfl⟩,le_antisymm l u⟩

/-- This holds for *every point of the half-plane*, not just the set on
which compactness applies. -/
theorem affine_compact_onto_identity {K:Set UpperHalfPlane} (compact:IsCompact K)
    (hne:K.Nonempty) (F:UpperHalfPlane→UpperHalfPlane) (eq:F '' K=K) (a b:ℝ) (pos:0<a)
    (read:∀z,((F z:UpperHalfPlane):ℂ)=(a:ℂ)*z+b) :
    a=1 ∧ b=0 ∧ ∀z,F z=z := by
  have I (z:UpperHalfPlane) : (F z).im=a*z.im := by
    have e:=congrArg Complex.im (read z)
    simpa only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,UpperHalfPlane.coe_im] using e
  have R (z:UpperHalfPlane) : (F z).re=a*z.re+b := by
    have e:=congrArg Complex.re (read z)
    simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,UpperHalfPlane.coe_re] using e
  obtain ⟨m,⟨z,_,rfl⟩,h⟩:=affine_extremum compact hne UpperHalfPlane.im
    UpperHalfPlane.continuous_im.continuousOn F eq a 0 pos (fun z _=>by simpa using I z)
  have a1:a=1 := by nlinarith only [h,z.im_pos]
  obtain ⟨m,_,h⟩:=affine_extremum compact hne UpperHalfPlane.re UpperHalfPlane.continuous_re.continuousOn
    F eq a b pos (fun z _=>R z)
  have b0:b=0 := by rw [a1,one_mul] at h;linarith
  exact ⟨a1,b0,fun z=>UpperHalfPlane.ext (by simpa [a1,b0] using read z)⟩

#print axioms affine_compact_onto_identity
end KiwiLean.R405
