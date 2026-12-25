module

public import KiwiLean.R420.QuotientDirections
public import KiwiLean.R420.Multiplier

public section

/-! # Exchange in a generic middle degree

Anisotropy of middle squares gives injectivity of multiplication by the
square of the sum of the variables. Differentiating a putative kernel
element supplies the missing factor of the sum itself.
-/
noncomputable section
namespace KiwiLean.R420
open Module
set_option autoImplicit false

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {l x : A} {m d : ℕ} {tr : A →ₗ[K] K}

structure Socle (U : Submodule K A) (d : ℕ) (tr : A →ₗ[K] K) : Prop where
  lower : ∀ i < d, ∀ a ∈ U ^ i, (∀ u ∈ U, u*a = 0) → a = 0
  top : ∀ a ∈ U ^ d, tr a = 0 → a = 0
  low : ∀ i < d, ∀ a ∈ U ^ i, tr a = 0

@[expose] def Anisotropic (U : Submodule K A) (s : ℕ) : Prop :=
  ∀ a ∈ U ^ s, a^2 = 0 → a = 0

@[expose] def Invisible (U : Submodule K A) (m : ℕ) (l x : A) :=
  ∀ a ∈ U ^ m, ∃ b ∈ U ^ m, l*b = x*a

variable (soc : Socle U d tr) (hd : d = m+1+(m+1))
    (an : Anisotropic U (m+1)) (hl : l ∈ U) (dirs : FullVariation U l)

include an hl in
theorem cancel_to_linear (a : A) (ha : a ∈ U ^ m) (h : l^2 * a = 0) : l * a = 0 := by
  apply an
  · rw [pow_succ']
    exact Submodule.mul_mem_mul hl ha
  rw [mul_pow,sq a,← mul_assoc,h,zero_mul]

include an hl dirs soc hd in
theorem regular_square : Regular (U ^ m) (l^2) := by
  intro a ha
  have zero := cancel_to_linear an hl _ a.property ha
  apply Subtype.ext
  apply soc.lower m (by omega) _ a.property
  apply dirs
  rintro u ⟨D,du,mul,deg⟩
  have t := congrArg D zero
  rw [mul,du,map_zero] at t
  have z : l^2 * D a = 0 := by
    rw [sq,mul_assoc,eq_neg_of_add_eq_zero_right t,mul_neg,mul_left_comm,zero,mul_zero,neg_zero]
  rw [cancel_to_linear an hl _ (deg _ _ a.property) z,add_zero] at t
  exact t

theorem Regular.cancel {E : Submodule K A} (r : Regular E (l^2))
    {a b : E} (eq : l * (a:A) = l * (b:A)) : a = b := by
  apply sub_eq_zero.mp
  apply r
  rw [Submodule.coe_sub,sq,mul_assoc,mul_sub,eq,sub_self,mul_zero]

theorem Invisible.represents (h : Invisible U m l x) (r : Regular (U^m) (l^2)) :
    ∃ F : Module.End K ↥(U^m : Submodule K A), Represents (U^m) l x F := by
  have b (a : ↥(U^m : Submodule K A)) : ∃ t : ↥(U^m : Submodule K A), l*t = x*a := by
    obtain ⟨t,ht,eq⟩ := h a a.property
    exact ⟨⟨t,ht⟩,eq⟩
  choose f hf using b
  let F : Module.End K ↥(U^m : Submodule K A) := {
    toFun := f
    map_add' := by
      intro a b
      apply r.cancel
      rw [hf,Submodule.coe_add,Submodule.coe_add,mul_add,mul_add,hf,hf]
    map_smul' := by
      intro c a
      apply r.cancel
      rw [hf,RingHom.id_apply,Submodule.coe_smul_of_tower,Submodule.coe_smul_of_tower,
        mul_smul_comm,mul_smul_comm,hf] }
  exact ⟨F,hf⟩

theorem Represents.variation {F : Module.End K ↥(U^m : Submodule K A)}
    (h : Represents (U^m) l x F) {u : A} (hu : CanVary U l u) :
    ∃ y G, Variation l x u y F G := by
  obtain ⟨D,du,mul,deg⟩ := hu
  let d (a : ↥(U^m : Submodule K A)) : ↥(U^m : Submodule K A) := ⟨D a,deg _ _ a.property⟩
  refine ⟨D x,fun a => d (F a) - F (d a),h,fun a => ?_⟩
  have t := congrArg D (h a)
  rw [mul,mul,du] at t
  rw [Submodule.coe_sub,mul_sub,h,← add_sub_assoc]
  exact sub_eq_of_eq_add t

include soc hd an hl dirs in
theorem exchange [FiniteDimensional K A] [CharZero K] (h : Invisible U m l x) :
    ∃ F : Module.End K ↥(U^m : Submodule K A), Represents (U^m) l x F ∧
      ∀ a b, (F a : A) * b = (a : A) * F b := by
  have r := regular_square soc hd an hl dirs
  obtain ⟨F,f⟩ := h.represents r
  have semi : F.IsSemisimple := by
    apply multiplier_semisimple tr _ f
    intro a hz
    apply r
    have mem : l * (a:A) ∈ U ^ (m+1) := by
      rw [pow_succ']
      exact Submodule.mul_mem_mul hl a.property
    have q := soc.top _ (by rw [hd,pow_add,sq]; exact Submodule.mul_mem_mul mem mem) hz
    rw [sq,mul_assoc,an _ mem q,mul_zero]
  refine ⟨F,f,fun a b => sub_eq_zero.mp ?_⟩
  apply soc.lower (m+m) (by omega)
  · rw [pow_add]
    exact Submodule.sub_mem _ (Submodule.mul_mem_mul (F a).property b.property)
      (Submodule.mul_mem_mul a.property (F b).property)
  apply dirs
  intro u hu
  obtain ⟨y,G,jet⟩ := f.variation hu
  rw [mul_sub,variation_exchange r semi jet,sub_self]

#print axioms regular_square
#print axioms exchange
end KiwiLean.R420
