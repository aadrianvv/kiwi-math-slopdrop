module

public import KiwiLean.R420.Socle

public section

/-! # Duality on a hyperplane section

If the quotient to a section has kernel annihilated by a nonzero
linear form x, multiplication by x identifies each homogeneous part of
the section with its image upstairs. Duality shows that this image
contains every form of the same degree annihilating the kernel.
-/
noncomputable section
namespace KiwiLean.R420.Section
open Module
set_option autoImplicit false

variable {K A R : Type*} [Field K] [CommRing A] [CommRing R] [Algebra K A] [Algebra K R]

structure Slice (U : Submodule K A) (T : Submodule K R)
    (π : A →ₐ[K] R) (x : A) : Prop where
  onto : U.map π.toLinearMap = T
  linear : x ∈ U
  nz : x ≠ 0
  ker : ∀ a : A, π a = 0 → x*a = 0

namespace Slice
variable {U : Submodule K A} {T : Submodule K R} {π : A →ₐ[K] R} {x l : A}
    (h : Slice U T π x) {d i k : ℕ} {tr : A →ₗ[K] K} {τ : R →ₗ[K] K}
    (soc : Socle U (d+1) tr) (top : Socle T d τ)

include h
theorem lift {a : R} (ha : a ∈ T ^ i) : ∃ b ∈ U ^ i, π b = a := by
  rw [← h.onto,← Submodule.map_pow] at ha
  exact ha

theorem project {a : A} (ha : a ∈ U ^ i) : π a ∈ T ^ i := by
  rw [← h.onto,← Submodule.map_pow]
  exact ⟨_,ha,rfl⟩

include soc top

private theorem top_inj {a : A} (ha : a ∈ U ^ d) (z : x*a = 0) : π a = 0 := by
  apply top.top _ (h.project ha)
  by_contra ht
  apply h.nz
  apply soc.strip (j:=d) (i:=1) (by omega) (by rw [pow_one]; exact h.linear)
  intro b hb
  let c := τ (π b) / τ (π a)
  have e : π (b - c • a) = 0 := by
    apply top.top _ (h.project (Submodule.sub_mem _ hb (Submodule.smul_mem _ _ ha)))
    rw [map_sub,map_smul,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]
  have v := h.ker _ e
  rwa [mul_sub,mul_smul_comm,z,smul_zero,sub_zero] at v

theorem inj (le : i ≤ d) {a : A} (ha : a ∈ U ^ i) (z : x*a = 0) : π a = 0 := by
  apply top.strip (j:=d-i) (by omega) (h.project ha)
  intro b hb
  obtain ⟨c,hc,rfl⟩ := h.lift hb
  rw [← map_mul]
  apply h.top_inj soc top
  · have eq : U ^ d = U ^ i * U ^ (d-i) := by rw [← pow_add,Nat.add_sub_of_le le]
    rw [eq]
    exact Submodule.mul_mem_mul ha hc
  rw [← mul_assoc,z,zero_mul]

theorem divide [FiniteDimensional K A] (le : i+1 ≤ d+1) {b : A} (hb : b ∈ U ^ (i+1))
    (ann : ∀ a : A, π a = 0 → a*b = 0) : ∃ c ∈ U ^ i, x*c = b := by
  let M := (U ^ i).map (LinearMap.mul K A x)
  suffices b ∈ M from this
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff M _).mp
  intro f hf
  obtain ⟨a,ha,rep⟩ := soc.represent (i:=d-i) (j:=i+1) (by omega) f
  rw [← rep _ hb,ann,map_zero]
  apply h.inj soc top (by omega) ha
  rw [mul_comm]
  apply soc.separate (i:=d-i+1) (j:=i) (by omega)
  · rw [pow_succ]
    exact Submodule.mul_mem_mul ha h.linear
  intro c hc
  rw [mul_assoc,rep]
  · exact (Submodule.mem_dualAnnihilator _).mp hf _ ⟨_,hc,rfl⟩
  rw [pow_succ']
  exact Submodule.mul_mem_mul h.linear hc

theorem regular (le : k ≤ d) (reg : Regular (U ^ (k+1)) (l^2)) :
    Regular (T^k) ((π l)^2) := by
  rintro ⟨a,ha⟩ z
  obtain ⟨c,hc,rfl⟩ := h.lift ha
  apply Subtype.ext
  apply h.inj soc top le hc
  have hc' : x*c ∈ U ^ (k+1) := by
    rw [pow_succ']
    exact Submodule.mul_mem_mul h.linear hc
  suffices (⟨x*c,hc'⟩ : ↥(U ^ (k+1) : Submodule K A)) = 0 from
    congrArg Subtype.val this
  apply reg
  change l^2 * (x*c) = 0
  rw [mul_left_comm]
  apply h.ker
  rw [map_mul,map_pow]
  exact z

theorem all [FiniteDimensional K A] (le : k+1 ≤ d) (hl : l ∈ U)
    (inv : Invisible U (k+1) l x)
    (clean : ∀ b ∈ U ^ (k+1), (∃ a : A, l*b = x*a) → ∀ e : A, π e = 0 → e*b = 0) :
    ∀ y ∈ T, Invisible T k (π l) y := by
  intro y hy a ha
  obtain ⟨u,hu,rfl⟩ := show ∃ u ∈ U, π u = y by rw [← h.onto] at hy; exact hy
  obtain ⟨v,hv,rfl⟩ := h.lift ha
  have uv : u*v ∈ U ^ (k+1) := by rw [pow_succ']; exact Submodule.mul_mem_mul hu hv
  obtain ⟨b,hb,eq⟩ := inv _ uv
  obtain ⟨c,hc,rfl⟩ := h.divide soc top (by omega) hb (clean _ hb ⟨_,eq⟩)
  refine ⟨_,h.project hc,?_⟩
  rw [← map_mul,← map_mul,← sub_eq_zero,← map_sub]
  apply h.inj soc top le
  · refine Submodule.sub_mem _ ?_ uv
    rw [pow_succ']
    exact Submodule.mul_mem_mul hl hc
  rw [mul_sub,mul_left_comm,eq,sub_self]

#print axioms all
#print axioms regular
end Slice
end KiwiLean.R420.Section
