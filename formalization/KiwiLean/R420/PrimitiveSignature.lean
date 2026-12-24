module

public import KiwiLean.R420.PositiveTrace
import Mathlib.Tactic.Linarith

public section

/-! # Negative subspaces from the lower primitive parts -/
noncomputable section
namespace KiwiLean.R420.Signature
open Module
set_option autoImplicit false

variable {A : Type*} [CommRing A] [Algebra ℝ A]
    {l : A} {U E F : Submodule ℝ A} {tr : A →ₗ[ℝ] ℝ} {m k : ℕ}

@[expose] def Negative (tr : A →ₗ[ℝ] ℝ) (m : ℕ) (E : Submodule ℝ A) :=
  ∀ a ∈ E, a ≠ 0 → (-1:ℝ)^m * tr (a*a) < 0

theorem flip (ne : (-1:ℝ)^k ≠ (-1:ℝ)^m) : (-1:ℝ)^m = -(-1:ℝ)^k := by
  rcases neg_one_pow_eq_or ℝ k with h|h <;> rcases neg_one_pow_eq_or ℝ m with e|e <;>
    first | exact (ne (h.trans e.symm)).elim | simp [h,e]

theorem Negative.le (neg : Negative tr m E) (x : A) (hx : x ∈ E) :
    (-1:ℝ)^m * tr (x*x) ≤ 0 := by
  by_cases z : x = 0
  · simp [z]
  exact (neg _ hx z).le

theorem Negative.direct (neg : Negative tr m E)
    (orth : ∀ x ∈ E, ∀ y ∈ F, x*y = 0) : Disjoint E F := by
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  by_contra ne
  have a := neg _ hx ne
  rw [orth x hx x hy,map_zero,mul_zero] at a
  exact lt_irrefl _ a

theorem Negative.sup (neg : Negative tr m E) (other : Negative tr m F)
    (orth : ∀ x ∈ E, ∀ y ∈ F, x*y = 0) : Negative tr m (E ⊔ F) := by
  intro a ha nz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp ha
  rw [add_mul,mul_add,mul_add,mul_comm y x,orth x hx y hy,add_zero,zero_add,map_add,mul_add]
  by_cases z : y = 0
  · rw [z,add_zero] at nz
    exact add_neg_of_neg_of_nonpos (neg _ hx nz) (other.le _ hy)
  exact add_neg_of_nonpos_of_neg (neg.le _ hx) (other _ hy z)

variable [FiniteDimensional ℝ A]

theorem rank_sup (neg : Negative tr m E) (orth : ∀ x ∈ E, ∀ y ∈ F, x*y = 0) :
    finrank ℝ ↥(E ⊔ F : Submodule ℝ A) = finrank ℝ E + finrank ℝ F := by
  have eq := Submodule.finrank_sup_add_finrank_inf_eq E F
  rwa [(neg.direct orth).eq_bot,finrank_bot,add_zero] at eq

theorem primitive (hl : l ∈ U) (le : k ≤ m)
    (ne : (-1:ℝ)^k ≠ (-1:ℝ)^m)
    (hr : ∀ a ∈ U ^ k, l^(2*(m-k)+1)*a = 0 → a ≠ 0 →
      0 < (-1:ℝ)^k * tr (l^(2*(m-k)) * a * a)) :
    ∃ F : Submodule ℝ A, F ≤ U ^ m ∧ Negative tr m F ∧
      (∀ a ∈ F, l^(m-k) ∣ a ∧ l^(m-k+1)*a = 0) ∧
      finrank ℝ (U ^ k : Submodule ℝ A) ≤
        finrank ℝ (U ^ (m+m+1-k) : Submodule ℝ A) + finrank ℝ F := by
  let s := m-k
  let B := U ^ k
  let T := U ^ (m+m+1-k)
  have he (a : B) : l^(2*s+1)*a.val ∈ T := by
    have eq : T = U ^ (2*s+1) * U ^ k := by
      unfold T s
      rw [← pow_add,show 2*(m-k)+1+k=m+m+1-k by omega]
    rw [eq]
    exact Submodule.mul_mem_mul (U.pow_mem_pow hl _) a.property
  let g : B →ₗ[ℝ] T := ((LinearMap.mul ℝ A (l^(2*s+1))).comp B.subtype).codRestrict T he
  let J := g.ker
  let j : J →ₗ[ℝ] A := (LinearMap.mul ℝ A (l^s)).comp (B.subtype.comp J.subtype)
  have zero (x : J) : l^(2*s+1)*x.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  have strict (x : J) (nx : x ≠ 0) : (-1:ℝ)^m * tr (j x * j x) < 0 := by
    have nx' : x.val.val ≠ 0 := fun h => nx (Subtype.ext (Subtype.ext h))
    have eq : j x * j x = l^(2*s) * x.val.val * x.val.val := by
      change l^s * x.val.val * (l^s * x.val.val) = _
      rw [two_mul,pow_add]
      ac_rfl
    rw [eq,flip ne,neg_mul]
    exact neg_neg_of_pos (hr _ x.val.property (zero _) nx')
  have inj : Function.Injective j := by
    intro x y e
    apply sub_eq_zero.mp
    by_contra ne
    have lt := strict (x-y) ne
    have hz : j (x-y) = 0 := (map_sub j x y).trans (sub_eq_zero.mpr e)
    rw [hz,zero_mul,map_zero,mul_zero] at lt
    exact lt_irrefl _ lt
  refine ⟨j.range,?_,?_,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [show U^m = U^s * U^k by rw [← pow_add,Nat.sub_add_cancel le]]
    exact Submodule.mul_mem_mul (U.pow_mem_pow hl _) x.val.property
  · rintro _ ⟨x,rfl⟩ nx
    exact strict x (fun e => nx (e.symm ▸ map_zero j))
  · rintro _ ⟨x,rfl⟩
    refine ⟨⟨_,rfl⟩,?_⟩
    change l^(s+1)*(l^s*x.val.val) = 0
    rw [← mul_assoc,← pow_add,show s+1+s=2*s+1 by omega,zero]
  rw [LinearMap.finrank_range_of_inj inj]
  exact (g.finrank_range_add_finrank_ker).symm.le.trans
    (Nat.add_le_add_right (Submodule.finrank_le g.range) _)


theorem adjoin (le : E ≤ U) (neg : Negative tr m E) (div : ∀ b ∈ E, l ∣ b)
    {a : A} (ha : a ∈ U) (nz : a ≠ 0) (zero : l * a = 0)
    (bad : (-1:ℝ)^m * tr (a*a) ≤ 0) :
    ∃ T : Submodule ℝ A, T ≤ U ∧ (∀ b ∈ T, (-1:ℝ)^m * tr (b*b) ≤ 0) ∧
      finrank ℝ T = finrank ℝ E + 1 := by
  let L := ℝ ∙ a
  have orth (x : A) (hx : x ∈ E) (y : A) (hy : y ∈ L) : x*y = 0 := by
    obtain ⟨b,rfl⟩ := div _ hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [mul_smul_comm,mul_right_comm,zero,zero_mul,smul_zero]
  refine ⟨E ⊔ L,sup_le le (by unfold L; rwa [Submodule.span_singleton_le_iff_mem]),?_,?_⟩
  · intro b hb
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hb
    rw [add_mul,mul_add,mul_add,mul_comm y x,orth x hx y hy,add_zero,zero_add,map_add,mul_add]
    apply add_nonpos (neg.le x hx)
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      mul_left_comm,mul_left_comm ((-1:ℝ)^m),← mul_assoc]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg c) bad
  rw [rank_sup neg orth,show finrank ℝ L = 1 from finrank_span_singleton nz]

#print axioms primitive
#print axioms adjoin
end KiwiLean.R420.Signature
