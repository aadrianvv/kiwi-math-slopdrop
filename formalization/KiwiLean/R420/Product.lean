module

public import KiwiLean.R420.Primitive

/-! # The unital algebra of invisible linear forms -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open Module
set_option autoImplicit false

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {tr : A →ₗ[K] K} {d k m : ℕ} {l : A}

@[expose] def hidden (U : Submodule K A) (m : ℕ) (l : A) : Submodule K A where
  carrier := {x | x ∈ U ∧ Invisible U m l x}
  zero_mem' := ⟨U.zero_mem,fun _ _ => ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_mul]⟩⟩
  add_mem' := by
    rintro a b ⟨ha,u⟩ ⟨hb,w⟩
    refine ⟨U.add_mem ha hb,?_⟩
    intro c hc
    obtain ⟨s,hs,e⟩ := u c hc
    obtain ⟨t,ht,f⟩ := w c hc
    exact ⟨s+t,Submodule.add_mem _ hs ht,by rw [mul_add,e,f,add_mul]⟩
  smul_mem' := by
    rintro a b ⟨hb,w⟩
    refine ⟨U.smul_mem a hb,?_⟩
    intro c hc
    obtain ⟨t,ht,f⟩ := w c hc
    exact ⟨a • t,Submodule.smul_mem _ a ht,by rw [mul_smul_comm,f,smul_mul_assoc]⟩

theorem regular_one (soc : Socle U d tr) (hd : k+1 ≤ d)
    (r : Regular (U^(k+1)) (l^2)) : Regular U (l^2) := by
  intro x hx
  apply Subtype.ext
  apply soc.strip (j:=k) (i:=1) (by omega)
  · rw [pow_one U]
    exact x.property
  intro c hc
  exact congrArg Subtype.val (r ⟨_,up x.property hc⟩ (by
    change l^2 * ((x:A)*c) = 0
    rw [← mul_assoc,hx,zero_mul]))

structure Table (W : Submodule K A) (l : A) where
  mul : W →ₗ[K] W →ₗ[K] W
  unit : l ∈ W
  law : ∀ a b, l * (mul a b : A) = (a:A) * b
  comm : ∀ a b, mul a b = mul b a
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one : ∀ a, mul ⟨l,unit⟩ a = a

variable {W : Submodule K A}

theorem table (unit : l ∈ W) (reg : Regular W (l^2))
    (mul : ∀ a b : W, ∃ z : W, l * (z:A) = (a:A) * b) :
    Nonempty (Table W l) := by
  choose f h using mul
  let M := LinearMap.mk₂ K f
    (by intro a b c; apply reg.cancel; simp only [Submodule.coe_add,mul_add,h,add_mul])
    (by intro a b c; apply reg.cancel; simp only [Submodule.coe_smul_of_tower,
      mul_smul_comm,h,smul_mul_assoc])
    (by intro a b c; apply reg.cancel; simp only [Submodule.coe_add,mul_add,h])
    (by intro a b c; apply reg.cancel; simp only [Submodule.coe_smul_of_tower,
      mul_smul_comm,h])
  have law (a b : W) : l * (M a b:A) = (a:A)*b := h a b
  refine ⟨⟨M,unit,law,?_,?_,?_⟩⟩
  · intro a b
    apply reg.cancel
    rw [law,law,mul_comm]
  · intro a b c
    apply sub_eq_zero.mp
    apply reg
    rw [Submodule.coe_sub,mul_sub,sq l,mul_assoc l l,mul_assoc l l,
      law,law,← mul_assoc,law,mul_left_comm l (a:A),law,mul_assoc,sub_self]
  intro a
  apply reg.cancel
  exact law _ _

theorem polarize [CharZero K] (sqW : ∀ x ∈ W, ∃ z ∈ W, l*z = x^2)
    (a b : W) : ∃ z : W, l * (z:A) = (a:A) * b := by
  obtain ⟨p,hp,e⟩ := sqW _ a.property
  obtain ⟨q,hq,f⟩ := sqW _ b.property
  obtain ⟨t,ht,g⟩ := sqW _ (W.add_mem a.property b.property)
  refine ⟨⟨_,W.smul_mem (2:K)⁻¹ (W.sub_mem (W.sub_mem ht hp) hq)⟩,?_⟩
  change l * ((2:K)⁻¹ • (t-p-q)) = _
  rw [mul_smul_comm,mul_sub,mul_sub,g,e,f,
    show ((a:A)+b)^2 - (a:A)^2 - (b:A)^2 = (2:K) • ((a:A)*b) by rw [two_smul]; ring,
    inv_smul_smul₀ two_ne_zero]

#print axioms table
#print axioms polarize
end KiwiLean.R420.Natural
