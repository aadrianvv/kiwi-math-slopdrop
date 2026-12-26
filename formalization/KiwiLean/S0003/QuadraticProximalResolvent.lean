import KiwiLean.S0003.ShiftedWeakEquation
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-! Compact positive self-adjoint resolvent on the *original* L². Its kernel is
exactly the orthogonal complement of the effective domain; no density
claim is made there when the obstacle has positive volume. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Metric
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {K : Submodule ℝ H}

/-- One operator simultaneously satisfies all physical variational identities. -/
structure ActualShiftedResolvent (Q : NonnegativeQuadraticEnergy K) where
  R : H →L[ℝ] H
  range_mem : ∀f,R f∈K
  weak : ∀f,Q.Weak f ⟨R f,range_mem f⟩
  symmetric : ∀f g,⟪R f,g⟫=⟪f,R g⟫
  positive : ∀f,0≤⟪R f,f⟫
  contraction : ‖R‖≤1
  compact : IsCompactOperator R
  kernel : ∀f,R f=0 ↔ ∀v:K,⟪f,(v:H)⟫=0

theorem construct_proximal_resolvent (Q : NonnegativeQuadraticEnergy K)
    (solve : ∀f:H,∃u:K,Q.Weak f u)
    (compact : ∃T:Set H,IsCompact T ∧ ∀v:K,‖(v:H)‖≤1 → Q.E v≤1 → (v:H)∈T) :
    Nonempty (ActualShiftedResolvent Q) := by
  choose U read using solve
  let L : H →ₗ[ℝ] H := {
    toFun := fun f=>(U f:H)
    map_add' := fun f g=>congrArg (fun z:K=>(z:H)) (Q.weak_unique (read (f+g)) (Q.weak_add (read f) (read g)))
    map_smul' := fun c f=>congrArg (fun z:K=>(z:H)) (Q.weak_unique (read (c • f)) (Q.weak_smul c (read f))) }
  let R : H →L[ℝ] H := L.mkContinuous 1 (fun f=>by
    change ‖(U f:H)‖≤1*‖f‖
    rw [one_mul]
    exact Q.weak_norm f (U f) (read f))
  have rr (f:H):R f=(U f:H):=rfl
  have kept (f:H):R f∈K:=(U f).property
  have comp : IsCompactOperator R := by
    obtain ⟨T,cp,sub⟩:=compact
    apply (isCompactOperator_iff_image_closedBall_subset_compact R.toLinearMap zero_lt_one).mpr
    refine ⟨T,cp,?_⟩
    rintro y ⟨f,hf,rfl⟩
    have nf : ‖f‖≤1 := mem_closedBall_zero_iff.mp hf
    apply sub (U f) ((Q.weak_norm f _ (read f)).trans nf)
    exact (Q.weak_energy _ _ (read f)).trans (by simpa using pow_le_pow_left₀ (norm_nonneg f) nf 2)
  refine ⟨{ R:=R, range_mem:=kept, weak:=fun f=>read f, compact:=comp,
            symmetric:=?_, positive:=?_, contraction:=?_, kernel:=?_ }⟩
  · intro f g
    have hf := read f (U g)
    have hg := read g (U f)
    change ⟪(U f:H),g⟫=⟪f,(U g:H)⟫
    calc
      _ = ⟪g,(U f:H)⟫ := real_inner_comm g _
      _ = ⟪(U g:H),(U f:H)⟫+energyPolar Q.E (U g) (U f) := hg.symm
      _ = ⟪(U f:H),(U g:H)⟫+energyPolar Q.E (U f) (U g) :=
        congrArg₂ (·+·) (real_inner_comm (U f:H) (U g:H)) (polar_symm Q.E Q.hom (U g) (U f))
      _ = _ := hf
  · intro f
    have h := read f (U f)
    rw [Q.polar_self,real_inner_self_eq_norm_sq] at h
    rw [rr,real_inner_comm,←h]
    exact add_nonneg (sq_nonneg _) (Q.nn _)
  · apply R.opNorm_le_bound zero_le_one
    intro f
    rw [rr,one_mul]
    exact Q.weak_norm _ _ (read f)
  · intro f
    constructor
    · intro h v
      have z:U f=0:=Subtype.ext h
      have e:=read f v
      rw [z,Submodule.coe_zero,inner_zero_left,polar_zero_left Q.E Q.hom,add_zero] at e
      exact e.symm
    · intro ortho
      have z : Q.Weak f 0 := by
        intro v
        rw [Submodule.coe_zero,inner_zero_left,polar_zero_left Q.E Q.hom,add_zero,ortho]
      exact congrArg (fun x:K=>(x:H)) (Q.weak_unique (read f) z)

#print axioms construct_proximal_resolvent
end KiwiLean.S0003
