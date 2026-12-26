import KiwiLean.S0047.FlipCharacter
import TauCeti.RepresentationTheory.CharacterTable.Values

/-! Actual eigencharacters of any commuting involution, including the
normalized Specht sign associator restricted to even permutations. -/
namespace KiwiLean.S0047.Assoc
open Module LinearMap
noncomputable section

structure InvolutionOn {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) where
  op : V →ₗ[ℂ] V
  square : ∀v,op (op v)=v
  commute : ∀g v,op (ρ g v)=ρ g (op v)

namespace InvolutionOn
variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (J : InvolutionOn ρ)

def eig (b : Bool) : Subrepresentation ρ where
  toSubmodule := Module.End.eigenspace J.op (flipSign ℂ b)
  apply_mem_toSubmodule g x hx := by
    change x∈Module.End.eigenspace _ _ at hx
    change ρ g x∈Module.End.eigenspace _ _
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [J.commute,hx,map_smul]

def project (b : Bool) : V→ₗ[ℂ]V :=
  (2:ℂ)⁻¹ • (LinearMap.id + flipSign ℂ b • J.op)

private theorem projected (b : Bool) (x : V) : J.project b x∈(J.eig b).toSubmodule := by
  change _ ∈ Module.End.eigenspace _ _
  rw [Module.End.mem_eigenspace_iff]
  cases b <;> simp [project,flipSign,J.square,add_comm]

private theorem fixed (b : Bool) (x : (J.eig b).toSubmodule) : J.project b x.val=x.val := by
  have hx : J.op x.val=flipSign ℂ b • x.val := Module.End.mem_eigenspace_iff.mp x.property
  have e : flipSign ℂ b * flipSign ℂ b=1 := by cases b <;> simp [flipSign]
  simp only [project,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.id_apply,hx,smul_smul]
  rw [e,one_smul,←two_smul ℂ,smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ)≠0),one_smul]

/-- The trace of an arbitrary endomorphism that preserves this eigenspace
is evaluated on the *original* space by the explicit signed projector. -/
theorem eig_trace [FiniteDimensional ℂ V] (b : Bool) (A : V→ₗ[ℂ]V)
    (keep : ∀x∈(J.eig b).toSubmodule,A x∈(J.eig b).toSubmodule) :
    trace ℂ (J.eig b).toSubmodule (A.restrict keep) =
    (2:ℂ)⁻¹*(trace ℂ V A + flipSign ℂ b*trace ℂ V (A.comp J.op)) := by
  let E:=J.eig b
  let i:=E.toSubmodule.subtype
  let p:=(J.project b).codRestrict E.toSubmodule (J.projected b)
  let a:=A.restrict keep
  have small : (a.comp p).comp i=a := by
    ext x;exact congrArg A (J.fixed b x)
  have big : i.comp (a.comp p)=A.comp (J.project b) := rfl
  change trace ℂ E.toSubmodule a=_
  rw [←small,trace_comp_comm',big]
  simp only [project,LinearMap.comp_smul,LinearMap.comp_add,LinearMap.comp_id,
    map_smul,map_add,smul_eq_mul]

/-- Works also when the involution has one zero-dimensional eigenspace. -/
theorem eig_character [FiniteDimensional ℂ V] (b : Bool) (g : G) :
    (J.eig b).toRepresentation.character g =
    (2:ℂ)⁻¹*(ρ.character g + flipSign ℂ b * trace ℂ V (J.op*ρ g)) := by
  let E:=J.eig b
  let i:=E.toSubmodule.subtype
  let p:=(J.project b).codRestrict E.toSubmodule (J.projected b)
  let a:=E.toRepresentation g
  have small : (a.comp p).comp i=a := by
    ext x
    exact congrArg (ρ g) (J.fixed b x)
  have big : i.comp (a.comp p)=(ρ g).comp (J.project b) := rfl
  change trace ℂ E.toSubmodule a=_
  rw [←small,trace_comp_comm',big]
  simp only [project,LinearMap.comp_smul,LinearMap.comp_add,LinearMap.comp_id,
    map_smul,map_add,smul_eq_mul,Representation.character]
  exact congrArg (fun z : ℂ => (2:ℂ)⁻¹*(trace ℂ V (ρ g)+flipSign ℂ b*z))
    (trace_mul_comm ℂ (ρ g) J.op)

theorem true_difference [FiniteDimensional ℂ V] (g : G) :
    (J.eig true).toRepresentation.character g - (J.eig false).toRepresentation.character g =
    trace ℂ V (J.op*ρ g) := by
  rw [J.eig_character,J.eig_character]
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem true_sum [FiniteDimensional ℂ V] (g : G) :
    (J.eig true).toRepresentation.character g + (J.eig false).toRepresentation.character g =
    ρ.character g := by
  rw [J.eig_character,J.eig_character]
  simp only [flipSign,ite_true,Bool.false_eq_true,ite_false]
  ring

end InvolutionOn

/-- Raw character inner products are nonnegative on taking real parts,
because the exact integer is an equivariant Hom dimension. -/
theorem cross_nonnegative {H U W : Type*} [Group H] [Fintype H] [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ H U) (τ : Representation ℂ H W) :
    0 ≤ ∑ g:H,(σ.character g*(starRingEnd ℂ (τ.character g))).re := by
  let _ : Invertible (Nat.card H:ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have e:=Representation.card_inv_mul_sum_char_mul_char_eq_finrank τ σ
  have raw : (∑ g:H,σ.character g*(starRingEnd ℂ (τ.character g))) =
      (Nat.card H:ℂ)*(Module.finrank ℂ (Representation.IntertwiningMap τ σ):ℂ) := by
    simp_rw [τ.conj_char]
    calc
      _ = (Nat.card H:ℂ)*((Nat.card H:ℂ)⁻¹*∑g:H,σ.character g*τ.character g⁻¹) := by
        rw [←mul_assoc,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'),one_mul]
      _ = _ := by rw [e]
  have R:=congrArg Complex.re raw
  simp only [Complex.re_sum,←Nat.cast_mul,Complex.natCast_re] at R
  rw [R];positivity

/-- The selected even subgroup does not require classifying its
irreducible representations. -/
theorem difference_energy {H U W : Type*} [Group H] [Fintype H] [AddCommGroup U]
    [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (σ : Representation ℂ H U) (τ : Representation ℂ H W) :
    ∑g:H,Complex.normSq (σ.character g-τ.character g) ≤
    ∑g:H,Complex.normSq (σ.character g+τ.character g) := by
  have P:=cross_nonnegative σ τ
  have E (u v : ℂ) : Complex.normSq (u+v)-Complex.normSq (u-v) =
      4*(u*(starRingEnd ℂ v)).re := by
    simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im];ring
  apply sub_nonneg.mp
  rw [←Finset.sum_sub_distrib]
  simp_rw [E];rw [←Finset.mul_sum]
  positivity

#print axioms InvolutionOn.eig_character
#print axioms difference_energy
end
end KiwiLean.S0047.Assoc
