module

public import KiwiLean.R420.Balance

/-! # The obstruction to multiplying two invisible forms

For a fixed invisible x write ℓ F(a) = x a in degree k+1. The defect
B(t,c) = t F(x c) − x F(t c) in degree k+2 exchanges its first input
with any outside factor. Indeed x annihilates the primitive middle
part, by duality. -/
public section
noncomputable section
namespace KiwiLean.R420.Natural
open Module
set_option autoImplicit false

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {tr : A →ₗ[K] K} {d k : ℕ} {l x : A}

structure Action (U : Submodule K A) (k : ℕ) (l x : A) (F : A →ₗ[K] A) : Prop where
  degree : ∀ a ∈ U ^ (k+1), F a ∈ U ^ (k+1)
  rep : ∀ a ∈ U ^ (k+1), l * F a = x * a

theorem action_of_invisible (r : Regular (U^(k+1)) (l^2))
    (inv : Invisible U (k+1) l x) : ∃ F : A →ₗ[K] A, Action U k l x F := by
  let E := U ^ (k+1)
  obtain ⟨G,rep⟩ := inv.represents r
  obtain ⟨F,eq⟩ := (E.subtype.comp G).exists_extend
  have b (a : A) (ha : a ∈ E) : F a = G ⟨a,ha⟩ := DFunLike.congr_fun eq ⟨a,ha⟩
  refine ⟨F,fun a ha => ?_,fun a ha => ?_⟩
  · rw [b a ha]
    exact (G _).property
  rw [b a ha]
  exact rep _

theorem up {a b : A} (ha : a ∈ U) (hb : b ∈ U^k) : a*b ∈ U^(k+1) := by
  rw [pow_succ' U]
  exact Submodule.mul_mem_mul ha hb

@[expose] def defect (x : A) (F : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun t c => t * F (x*c) - x * F (t*c))
    (by intros; simp only [add_mul,map_add,mul_add]; abel)
    (by intros; simp only [smul_mul_assoc,map_smul,mul_smul_comm,smul_sub])
    (by intros; simp only [mul_add,map_add]; abel)
    (by intros; simp only [mul_smul_comm,map_smul,smul_sub])

variable {F : A →ₗ[K] A} (f : Action U k l x F)
    (soc : Socle U d tr) (hd : d = k+2+(k+2)) (hx : x ∈ U)

theorem defect_apply (F : A →ₗ[K] A) (x t c : A) :
    defect x F t c = t * F (x*c) - x * F (t*c) := rfl

include f hx in
theorem degree {t c : A} (ht : t ∈ U) (hc : c ∈ U^k) :
    defect x F t c ∈ U^(k+2) :=
  Submodule.sub_mem _ (up ht (f.degree _ (up hx hc))) (up hx (f.degree _ (up ht hc)))

include f hx soc hd in
theorem primitive {y : A} (hy : y ∈ U^(k+2)) (zero : l*y = 0) : x*y = 0 := by
  apply soc.strip (j:=k+1) (by omega) (up hx hy)
  intro b hb
  rw [mul_right_comm,← f.rep b hb,mul_right_comm,zero,zero_mul]

include f hx soc hd in
theorem swap {t u c : A} (ht : t ∈ U) (hu : u ∈ U) (hc : c ∈ U^k) :
    defect x F t c * u = defect x F u c * t := by
  have h : x * (u * F (t*c) - t * F (u*c)) = 0 := by
    apply primitive f soc hd hx
      (Submodule.sub_mem _ (up hu (f.degree _ (up ht hc))) (up ht (f.degree _ (up hu hc))))
    rw [mul_sub,mul_left_comm l u,mul_left_comm l t,f.rep _ (up ht hc),
      f.rep _ (up hu hc)]
    ring
  rw [defect_apply,defect_apply]
  linear_combination -h

#print axioms swap
end KiwiLean.R420.Natural
