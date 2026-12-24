module

public import KiwiLean.R420.InertiaOrthogonal
public import KiwiLean.R420.LocalToGlobal

public section

/-! # Characterizing primitive signs by successive inertias -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module P26a.FaceRing P26a.FaceRing.Canonical Origin
set_option autoImplicit false

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    {l : A} {U : Submodule ℝ A} {tr : A →ₗ[ℝ] ℝ} {d i r : ℕ}

abbrev Grade (U : Submodule ℝ A) (i : ℕ) := ↥(U ^ i : Submodule ℝ A)

@[expose] def signed (U : Submodule ℝ A) (l : A) (tr : A →ₗ[ℝ] ℝ) (i r : ℕ) :
    Grade U i →ₗ[ℝ] Grade U i →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => (-1:ℝ)^i * tr (l^r * (x:A) * y))
    (by intros; simp only [Submodule.coe_add,mul_add,add_mul,map_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,mul_smul_comm,smul_mul_assoc,map_smul,
       smul_eq_mul]; ring)
    (by intros; simp only [Submodule.coe_add,mul_add,map_add])
    (by intros; simp only [Submodule.coe_smul_of_tower,mul_smul_comm,map_smul,smul_eq_mul]; ring)

theorem signed_apply (x y : Grade U i) :
    signed U l tr i r x y = (-1:ℝ)^i * tr (l^r * (x:A) * y) := rfl

theorem signed_symm (x y : Grade U i) :
    signed U l tr i r x y = signed U l tr i r y x := by rw [signed_apply,signed_apply,mul_right_comm]

variable (soc : Socle U d tr) (hl : l ∈ U)
include soc hl

theorem signed_rank (size : i+i+r=d) (reg : Regular (U ^ i) (l^r)) :
    finrank ℝ (signed U l tr i r).range = finrank ℝ (Grade U i) := by
  apply LinearMap.finrank_range_of_inj
  intro a b eq
  apply sub_eq_zero.mp
  apply reg
  apply soc.separate (i:=r+i) (j:=i) (by omega)
  · rw [pow_add]
    exact Submodule.mul_mem_mul (U.pow_mem_pow hl r) (a-b).property
  intro y hy
  let c : Grade U i := ⟨y,hy⟩
  have z : signed U l tr i r (a-b) c = 0 := by
    rw [map_sub,eq,sub_self,LinearMap.zero_apply]
  rw [signed_apply] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem signed_iff [FiniteDimensional ℝ A]
    (size : (i+1)+(i+1)+r=d)
    (this_reg : Regular (U ^ (i+1)) (l^r)) (prev_reg : Regular (U ^ i) (l^(r+2))) :
    (∀ a ∈ U ^ (i+1), l^(r+1)*a=0 → a ≠ 0 → 0 < (-1:ℝ)^(i+1) * tr (l^r*a*a)) ↔
      neg (signed U l tr (i+1) r) = pos (signed U l tr i (r+2)) := by
  let L : Grade U i →ₗ[ℝ] Grade U (i+1) :=
    ((LinearMap.mul ℝ A l).comp (U ^ i).subtype).codRestrict _
      (fun a => Natural.up hl a.property)
  let B := signed U l tr (i+1) r
  let C := signed U l tr i (r+2)
  have pull (x : Grade U i) : B (L x) (L x) = -C x x := by
    change (-1:ℝ)^(i+1) * tr (l^r * (l*x.val) * (l*x.val)) =
      -((-1:ℝ)^i * tr (l^(r+2) * x.val * x.val))
    rw [pow_succ,mul_neg_one,neg_mul,
      show l^r * (l*x.val) * (l*x.val) = l^(r+2) * x.val * x.val by rw [pow_add,sq]; ac_rfl]
  rw [← primitive_iff signed_symm signed_symm (signed_rank soc hl size this_reg)
    (signed_rank soc hl (by omega) prev_reg) pull]
  have orth (x : Grade U i) (a : Grade U (i+1)) : B (L x) a =
      (-1:ℝ)^(i+1) * tr (l^(r+1)*a.val*x.val) := by
    change (-1:ℝ)^(i+1) * tr (l^r * (l*x.val) * a.val) = _
    rw [pow_succ l,← mul_assoc (l^r),mul_right_comm (l^r*l)]
  constructor
  · intro h a zero ne
    apply h _ a.property _ (fun e => ne (Subtype.ext e))
    apply soc.separate (i:=r+1+(i+1)) (j:=i) (by omega)
    · rw [pow_add]
      exact Submodule.mul_mem_mul (U.pow_mem_pow hl _) a.property
    intro x hx
    have e := (orth ⟨x,hx⟩ a).symm.trans (zero _)
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  intro h a ha zero ne
  apply h ⟨a,ha⟩ _ (fun e => ne (congrArg Subtype.val e))
  intro x
  rw [orth]
  change (-1:ℝ)^(i+1) * tr (l^(r+1)*a*x.val) = 0
  rw [zero,zero_mul,map_zero,mul_zero]

omit soc hl in
theorem primitive_sign_iff {V : Type*} [Fintype V] {Δ : Complex V} {θ : Fin d → V → ℝ}
    (interp : Interpolates Δ θ) (size : (i+1)+(i+1)+r=d)
    (this_reg : Regular (linear Δ θ ^ (i+1)) ((descend Δ θ 1)^r))
    (prev_reg : Regular (linear Δ θ ^ i) ((descend Δ θ 1)^(r+2))) :
    PrimitiveSign Δ θ (i+1) r ↔ ∀ t, PositiveTrace Δ θ t →
      neg (signed (linear Δ θ) (descend Δ θ 1) t (i+1) r) =
        pos (signed (linear Δ θ) (descend Δ θ 1) t i (r+2)) := by
  let _ := Canonical.finite interp
  exact forall_congr' fun _ => forall_congr' fun h =>
    signed_iff h.1 (Section.form_linear _) size this_reg prev_reg

#print axioms primitive_sign_iff
end KiwiLean.R420.Signature
