module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.LinearAlgebra.Dimension.DivisionRing

@[expose] public section

/-!
# Graded pieces after adjoining one regular linear parameter

We use actual images of each original grade in the ideal quotient.
For a homogeneous ideal I and a degree-one element x, the kernel
of the ensuing quotient on grade n+1 is precisely multiplication
by x on the preceding grade. The proof projects a real ideal
decomposition to degree n+1; it does not assume a short exact
sequence or a grading on a separately supplied algebra.
-/

set_option autoImplicit false

namespace KiwiLean.R402.RegularLinearGradedReduction

open Module DirectSum

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (G : ℕ → Submodule K A)

/-- The actual degree-n image in A/I. -/
def quotientDegree (I : Ideal A) (n : ℕ) : Submodule K (A ⧸ I) :=
  (G n).map (Ideal.Quotient.mkₐ K I).toLinearMap

def gradeQuotient (I : Ideal A) (n : ℕ) : G n →ₗ[K] quotientDegree G I n :=
  ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict (G n)).codRestrict _
    (fun a => ⟨a.val,a.property,rfl⟩)

theorem gradeQuotient_surjective (I : Ideal A) (n : ℕ) :
    Function.Surjective (gradeQuotient G I n) := by
  intro a
  obtain ⟨r,hr,eq⟩ := a.property
  exact ⟨⟨r,hr⟩,Subtype.ext eq⟩

instance quotientDegree_finite [∀ n, Module.Finite K (G n)] (I : Ideal A) (n : ℕ) :
    Module.Finite K (quotientDegree G I n) :=
  Module.Finite.of_surjective _ (gradeQuotient_surjective G I n)

def factorDegree {I J : Ideal A} (includes : I ≤ J) (n : ℕ) :
    quotientDegree G I n →ₗ[K] quotientDegree G J n :=
  ((Ideal.Quotient.factorₐ K includes).toLinearMap.domRestrict (quotientDegree G I n)).codRestrict _
    (fun y => by
      obtain ⟨a,ha,eq⟩ := y.property
      change Ideal.Quotient.mk I a = y.val at eq
      exact ⟨a,ha,by
        change Ideal.Quotient.mk J a = Ideal.Quotient.factor includes y.val
        rw [← eq,Ideal.Quotient.factor_mk]⟩)

theorem factorDegree_surjective {I J : Ideal A} (includes : I ≤ J) (n : ℕ) :
    Function.Surjective (factorDegree G includes n) := by
  intro y
  obtain ⟨x,xEq⟩ := gradeQuotient_surjective G J n y
  refine ⟨gradeQuotient G I n x,?_⟩
  rw [← xEq]
  rfl

abbrev adjoinLinear (I : Ideal A) (x : A) : Ideal A := I ⊔ Ideal.span {x}

variable [GradedAlgebra G]

/-- Multiplication by the genuine residue of x, between successive
images of graded subspaces in the same quotient. -/
def multiplyDegree (I : Ideal A) {x : A} (degree : x ∈ G 1) (n : ℕ) :
    quotientDegree G I n →ₗ[K] quotientDegree G I (n+1) :=
  ((LinearMap.mulLeft K (Ideal.Quotient.mk I x)).domRestrict (quotientDegree G I n)).codRestrict _
    (fun y => by
      obtain ⟨a,ha,eq⟩ := y.property
      change Ideal.Quotient.mk I a = y.val at eq
      have inGrade : x * a ∈ G (n+1) := by
        have h := SetLike.GradedMul.mul_mem degree ha
        rwa [Nat.add_comm 1 n] at h
      refine ⟨x*a,inGrade,?_⟩
      change Ideal.Quotient.mk I (x*a) = Ideal.Quotient.mk I x * y.val
      rw [map_mul,eq])

theorem multiplyDegree_injective (I : Ideal A) {x : A} (degree : x ∈ G 1) (n : ℕ)
    (regular : IsSMulRegular (A ⧸ I) x) :
    Function.Injective (multiplyDegree G I degree n) := by
  intro a b eq
  apply Subtype.ext
  apply regular
  change Ideal.Quotient.mk I x * a.val = Ideal.Quotient.mk I x * b.val
  exact congrArg Subtype.val eq

private theorem proj_eq_self {n : ℕ} {a : A} (h : a ∈ G n) :
    GradedRing.proj G n a = a := by
  rw [GradedRing.proj_apply, DirectSum.decompose_of_mem G h, DirectSum.of_eq_same]

private theorem proj_mul_succ {n : ℕ} {x y : A} (degree : x ∈ G 1) :
    GradedRing.proj G (n+1) (x*y) = x * (DirectSum.decompose G y n : A) := by
  rw [GradedRing.proj_apply, Nat.add_comm n 1]
  exact DirectSum.coe_decompose_mul_add_of_left_mem G degree

private theorem proj_mul_zero {x y : A} (degree : x ∈ G 1) :
    GradedRing.proj G 0 (x*y) = 0 := by
  rw [GradedRing.proj_apply]
  exact DirectSum.coe_decompose_mul_of_left_mem_of_not_le G degree (by decide)

omit [GradedAlgebra G] in
private theorem witness_ideal {I : Ideal A} {x : A} {n : ℕ}
    {y : quotientDegree G I n}
    (killed : factorDegree G (show I ≤ adjoinLinear I x from le_sup_left) n y = 0) :
    ∃ a ∈ G n, Ideal.Quotient.mk I a = y.val ∧ a ∈ adjoinLinear I x := by
  obtain ⟨a,ha,eq⟩ := y.property
  change Ideal.Quotient.mk I a = y.val at eq
  refine ⟨a,ha,eq,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  have eq0 := congrArg Subtype.val killed
  change Ideal.Quotient.factor (show I ≤ adjoinLinear I x from le_sup_left) y.val = 0 at eq0
  rwa [← eq,Ideal.Quotient.factor_mk] at eq0

/-- The exact successor-degree kernel, for the actual factor of
the quotient ring and actual multiplication by the linear form. -/
theorem factorDegree_succ_ker {I : Ideal A} (homogeneous : I.IsHomogeneous G)
    {x : A} (degree : x ∈ G 1) (n : ℕ) :
    (factorDegree G (show I ≤ adjoinLinear I x from le_sup_left) (n+1)).ker =
      (multiplyDegree G I degree n).range := by
  ext y
  constructor
  · intro member
    obtain ⟨a,ha,eq,mem⟩ := witness_ideal G (LinearMap.mem_ker.mp member)
    obtain ⟨u,hu,v,hv,split⟩ := Submodule.mem_sup.mp mem
    obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have projected := congrArg (GradedRing.proj G (n+1)) split
    rw [map_add,proj_mul_succ G degree,proj_eq_self G ha] at projected
    let w := DirectSum.decompose G c n
    let fromGrade := gradeQuotient G I n w
    refine ⟨fromGrade,Subtype.ext ?_⟩
    change Ideal.Quotient.mk I x * Ideal.Quotient.mk I w.val = y.val
    have killedLeft : Ideal.Quotient.mk I (GradedRing.proj G (n+1) u) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneous (n+1) hu)
    rw [← map_mul, ← eq, ← projected, map_add, killedLeft, zero_add]
  · rintro ⟨z,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    change Ideal.Quotient.factor (show I ≤ adjoinLinear I x from le_sup_left)
      (Ideal.Quotient.mk I x * z.val) = 0
    have killed : Ideal.Quotient.mk (adjoinLinear I x) x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        ((show Ideal.span {x} ≤ adjoinLinear I x from le_sup_right) (Ideal.subset_span (by simp)))
    rw [map_mul,Ideal.Quotient.factor_mk,killed,zero_mul]

/-- No degree-zero class can be lost from adjoining a linear form. -/
theorem factorDegree_zero_ker {I : Ideal A} (homogeneous : I.IsHomogeneous G)
    {x : A} (degree : x ∈ G 1) :
    (factorDegree G (show I ≤ adjoinLinear I x from le_sup_left) 0).ker = ⊥ := by
  apply le_antisymm _ bot_le
  intro y member
  obtain ⟨a,ha,eq,mem⟩ := witness_ideal G (LinearMap.mem_ker.mp member)
  obtain ⟨u,hu,v,hv,split⟩ := Submodule.mem_sup.mp mem
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton.mp hv
  have projected := congrArg (GradedRing.proj G 0) split
  rw [map_add,proj_mul_zero G degree,add_zero,proj_eq_self G ha] at projected
  apply (Submodule.mem_bot K).mpr
  apply Subtype.ext
  change y.val = 0
  have killedLeft : Ideal.Quotient.mk I (GradedRing.proj G 0 u) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneous 0 hu)
  rwa [← eq, ← projected]

theorem finrank_adjoinLinear_zero {I : Ideal A} (homogeneous : I.IsHomogeneous G)
    {x : A} (degree : x ∈ G 1) :
    finrank K (quotientDegree G (adjoinLinear I x) 0) = finrank K (quotientDegree G I 0) := by
  let map := factorDegree G (show I ≤ adjoinLinear I x from le_sup_left) 0
  have injective : Function.Injective map := LinearMap.ker_eq_bot.mp (factorDegree_zero_ker G homogeneous degree)
  exact (LinearEquiv.ofBijective map ⟨injective,factorDegree_surjective G le_sup_left 0⟩).finrank_eq.symm

variable [∀ n, Module.Finite K (G n)]

theorem finrank_adjoinLinear_succ {I : Ideal A} (homogeneous : I.IsHomogeneous G)
    {x : A} (degree : x ∈ G 1) (regular : IsSMulRegular (A ⧸ I) x) (n : ℕ) :
    finrank K (quotientDegree G (adjoinLinear I x) (n+1)) + finrank K (quotientDegree G I n) =
      finrank K (quotientDegree G I (n+1)) := by
  have includes : I ≤ adjoinLinear I x := le_sup_left
  let map := factorDegree G includes (n+1)
  let mult := multiplyDegree G I degree n
  have quotient := (map.quotKerEquivOfSurjective (factorDegree_surjective G includes (n+1))).finrank_eq
  have image := (LinearEquiv.ofInjective mult (multiplyDegree_injective G I degree n regular)).finrank_eq
  have kernelDim : finrank K map.ker = finrank K (quotientDegree G I n) := by
    change finrank K (factorDegree G includes (n+1)).ker = _
    rw [factorDegree_succ_ker G homogeneous degree]
    exact image.symm
  have additive := map.ker.finrank_quotient_add_finrank
  rwa [quotient,kernelDim] at additive

end

end KiwiLean.R402.RegularLinearGradedReduction
