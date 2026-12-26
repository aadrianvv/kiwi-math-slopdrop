import KiwiLean.R405.CompactUpperAffine
import KiwiLean.R405.BoundaryAffineUniformization
import KiwiLean.R405.DiskDeckCyclic

/-! # The univalent disk branch has a genuine interior linearization center
The group normal forms concern the action on the actual upper half-plane.
An onto invariant nonempty compact set rules out a fixed-point-free Möbius
automorphism, because its one conjugate positive affine map would be the
identity. This supplies a center without assuming orbit recurrence there.
-/
namespace KiwiLean.R405
open Set Matrix Function
open scoped MatrixGroups UpperHalfPlane
noncomputable section

theorem sl_has_center_of_compact_onto (A:SL(2,ℝ)) {K:Set UpperHalfPlane}
    (compact:IsCompact K) (hn:K.Nonempty) (onto:(fun z:UpperHalfPlane=>A • z) '' K=K) :
    ∃o:UpperHalfPlane,A • o=o := by
  by_contra! h
  let G:GL (Fin 2) ℝ := A
  have pos : 0<G.val.det := by change 0<(A:Matrix (Fin 2) (Fin 2) ℝ).det;rw [A.property];norm_num
  have hf : ∀z:UpperHalfPlane,G • z≠z := h
  have bound := common_real_boundary_of_free G (fun _:Unit => G) pos hf (fun _ _ => rfl)
  have bd : (∀_:Unit,A 1 0=0) ∨ ∃r:ℝ,∀_:Unit,A 0 0*r+A 0 1=r*(A 1 0*r+A 1 1) := by
    simpa only [G,Matrix.SpecialLinearGroup.coe_GL_coe_matrix] using bound
  obtain ⟨H,a,b,ap,read⟩:=one_conjugacy_affine (fun _:Unit=>A) bd
  let s : UpperHalfPlane→UpperHalfPlane := (H • ·)
  let T : UpperHalfPlane→UpperHalfPlane := fun z=>H • (A • (H⁻¹ • z))
  have hs : Continuous s := continuous_const_smul (H:GL (Fin 2) ℝ)
  have equiv (z:UpperHalfPlane) : T (s z)=s (A • z) := by simp [T,s]
  have preserves : T '' (s '' K)=s '' K := by
    rw [Set.image_image]
    calc
      _ = (fun z:UpperHalfPlane=>s (A • z)) '' K := image_congr (fun z _=>equiv z)
      _ = s '' ((fun z:UpperHalfPlane=>A • z) '' K) := (image_image ..).symm
      _ = _ := by rw [onto]
  have fixed:= (affine_compact_onto_identity (compact.image hs) (hn.image s) T preserves
    (a ()) (b ()) (ap ()) (read ())).2.2
  have e:s (A • UpperHalfPlane.I)=s UpperHalfPlane.I := (equiv _).symm.trans (fixed _)
  exact h _ ((MulAction.injective H) e)

#print axioms sl_has_center_of_compact_onto
end
end KiwiLean.R405
