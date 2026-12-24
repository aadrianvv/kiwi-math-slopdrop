module

public import KiwiLean.P26a.QuadraticLifts
public import KiwiLean.P26a.ModTwoAnisotropy

public section

/-!
# One dimension more rigidity for spheres with no large missing faces

The degree-two Karu–Xiao assertion follows by lifting the characteristic
two result. A putative isotropic vector yields a homogeneous integral
representative, nonzero modulo two. Its sum-of-variables square is
nonzero modulo two and therefore spans the top component there. Rank
comparison lifts this spanning property to characteristic zero, where
the top component is also nonzero.

This discharges the last input to the face-ring proof of generic
rigidity and the edge and g-number bounds.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

open MvPolynomial Canonical RigidityMatrix

universe u

variable {V σ : Type u} [DecidableEq V] [Fintype V] {Δ : Complex V} {d : ℕ}

namespace Lift

theorem lift_anisotropy (h : Complex.HomologySphere 5 Δ)
    {z : Fin 5 → V → MvPolynomial σ ℤ} (interp : Interpolates Δ (rows z (low σ)))
    (high_data : Standard Δ (rows z (high σ))) (anis : SumAnisotropy Δ (rows z (low σ))) :
    SumAnisotropy Δ (rows z (high σ)) := by
  intro y hy zero
  by_contra ne
  obtain ⟨q,hom,nonzero,t,eq⟩ := lift_quadratic hy ne
  let p := ((∑ v : V, X v) * q) * q
  have pure : p.IsHomogeneous 5 :=
    ((IsHomogeneous.sum _ _ 1 (fun v _ => isHomogeneous_X _ v)).mul hom).mul hom
  have ne_mod : Canonical.project Δ (rows z (low σ)) (MvPolynomial.map (low σ) p) ≠ 0 := by
    intro van
    apply nonzero
    apply anis
    · rw [← component]
      exact ⟨_,(mem_homogeneousSubmodule _ _).mpr (hom.map _),rfl⟩
    · simp only [p,map_mul,map_sum,map_X] at van
      exact van
  apply top_nonzero h interp high_data (injective σ) pure ne_mod
  simp only [p,map_mul,map_sum,map_X,eq]
  rw [mul_smul_comm,mul_smul_comm,smul_mul_assoc]
  unfold vertex at zero
  rw [zero,smul_zero,smul_zero]

theorem karu_xiao : KaruXiao.{u} := by
  intro W _ _ Γ h
  let z : Fin 5 → W → MvPolynomial (Fin 5 × W) ℤ := fun i v => X (i,v)
  have specialize_rows (F : Type) [Field F] : rows z (specialize _ F) = Stars.generic F W := by
    funext i v
    exact specialize_X F (i,v)
  have l : rows z (low _) = Stars.generic (ZMod 2) W := specialize_rows (ZMod 2)
  have r : rows z (high _) = parameters W := specialize_rows ℚ
  rw [← r]
  apply lift_anisotropy h
  · rw [l]
    exact (Stars.generic_pivots _ h.homology.dim).interpolate
  · rw [r]
    exact Stars.standard_face_ring Γ h
  · rw [l]
    exact Cartier.mod_two h

end Lift

/-- The graph of a mod-two homology sphere with no missing face of
more than three vertices is generically rigid in one extra dimension. -/
theorem sphere_rigidity (hd : 5 ≤ d) (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    GenericallyRigid Δ.Edge (d+1) ∧ d+2 ≤ Fintype.card V ∧
      (d+1) * Fintype.card V - (d+2).choose 2 ≤ Δ.edgeCount ∧ g₁ V d ≤ Δ.g₂ d :=
  Stars.rigidity_of_karu_xiao Lift.karu_xiao hd h small

#print axioms Lift.karu_xiao
#print axioms sphere_rigidity

end KiwiLean.P26a.FaceRing
