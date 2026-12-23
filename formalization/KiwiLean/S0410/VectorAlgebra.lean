module

public import KiwiLean.S0410.VectorApolar

@[expose] public section

namespace KiwiLean.S0410.VectorAlgebra

open Module MvPolynomial KiwiLean.S0410.VectorApolar KiwiLean.S0410.PolynomialBasis

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ V : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev AlgebraOf {d : ℕ} (top : H σ K d →ₗ[K] V) := MvPolynomial σ K ⧸ apolarIdeal top

def quotientMap {d : ℕ} (top : H σ K d →ₗ[K] V) : MvPolynomial σ K →ₐ[K] AlgebraOf top :=
  Ideal.Quotient.mkₐ K (apolarIdeal top)

def grade {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) : Submodule K (AlgebraOf top) :=
  (H σ K r).map (quotientMap top).toLinearMap

theorem quotientMap_zero_iff {d : ℕ} (top : H σ K d →ₗ[K] V) (p : MvPolynomial σ K) :
    quotientMap top p = 0 ↔ p ∈ apolarIdeal top :=
  Ideal.Quotient.eq_zero_iff_mem

theorem grade_finrank {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    finrank K (grade top r) =
      finrank K (quotientPiece (apolarIdeal top) r) := by
  let f := (quotientMap top).toLinearMap.domRestrict (H σ K r)
  have ran : f.range = grade top r := LinearMap.range_domRestrict _ _
  have ker : f.ker = ((apolarIdeal top).restrictScalars K).comap (H σ K r).subtype := by
    ext p
    rw [LinearMap.mem_ker]
    exact quotientMap_zero_iff top p
  have rank := f.quotKerEquivRange.finrank_eq
  rw [ran, ker] at rank
  exact rank.symm

theorem grade_mul {d : ℕ} (top : H σ K d →ₗ[K] V) (r s : ℕ) :
    grade top r * grade top s ≤ grade top (r+s) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  exact ⟨p*q, MvPolynomial.homogeneousSubmodule_mul r s (Submodule.mul_mem_mul hp hq),
    map_mul (quotientMap top) p q⟩

theorem grade_above {d : ℕ} (top : H σ K d →ₗ[K] V) {r : ℕ} (above : d < r) :
    grade top r = ⊥ := by
  apply le_antisymm ?_ bot_le
  rintro _ ⟨p,hp,rfl⟩
  exact (Submodule.mem_bot K).mpr
    ((quotientMap_zero_iff top p).mpr (homogeneous_above_mem_apolar top hp above))

def trace {d : ℕ} (top : H σ K d →ₗ[K] V) : AlgebraOf top →ₗ[K] V :=
  ((apolarIdeal top).restrictScalars K).liftQ (extendTop top)
    (by
      intro p hp
      apply LinearMap.mem_ker.mpr
      have h : p ∈ apolarIdeal top := hp
      have vanish := h (1 : MvPolynomial σ K)
      rwa [mul_one] at vanish)

@[simp] theorem trace_quotientMap {d : ℕ} (top : H σ K d →ₗ[K] V) (p : MvPolynomial σ K) :
    trace top (quotientMap top p) = extendTop top p := rfl

theorem extendTop_at_top {d : ℕ} (top : H σ K d →ₗ[K] V) (p : H σ K d) :
    extendTop top p = top p := by
  apply congrArg top
  apply Subtype.ext
  exact MvPolynomial.homogeneousComponent_eq_self p.property

theorem top_ker {d : ℕ} (top : H σ K d →ₗ[K] V) :
    top.ker = ((apolarIdeal top).restrictScalars K).comap (H σ K d).subtype := by
  ext p
  rw [LinearMap.mem_ker]
  change top p = 0 ↔ (p : MvPolynomial σ K) ∈ apolarIdeal top
  rw [apolar_mem_iff_complement top p.property, Nat.sub_self]
  constructor
  · intro zero q
    have constant : (q : MvPolynomial σ K) = MvPolynomial.C ((q : MvPolynomial σ K).coeff 0) := by
      calc
        _ = MvPolynomial.homogeneousComponent 0 (q : MvPolynomial σ K) :=
          (MvPolynomial.homogeneousComponent_eq_self q.property).symm
        _ = _ := MvPolynomial.homogeneousComponent_zero _
    rw [constant, ← MvPolynomial.algebraMap_eq, mul_comm, ← Algebra.smul_def, map_smul]
    rw [extendTop_at_top top p, zero, smul_zero]
  · intro all
    let one : H σ K 0 := ⟨1,SetLike.GradedOne.one_mem⟩
    have h := all one
    change extendTop top ((p : MvPolynomial σ K)*1)=0 at h
    rw [mul_one, extendTop_at_top top p] at h
    exact h

theorem grade_top_finrank {d : ℕ} (top : H σ K d →ₗ[K] V) :
    finrank K (grade top d) = finrank K top.range := by
  have dim := top.quotKerEquivRange.finrank_eq
  rw [top_ker] at dim
  rw [grade_finrank]
  exact dim

theorem grade_top_finrank_of_surjective {d : ℕ} (top : H σ K d →ₗ[K] V)
    (surjective : Function.Surjective top) : finrank K (grade top d) = finrank K V := by
  rw [grade_top_finrank, LinearMap.range_eq_top.mpr surjective, finrank_top]

def quotientPairing {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    grade top r →ₗ[K] (grade top (d-r) →ₗ[K] V) where
  toFun x :=
    { toFun := fun y => trace top (x.val * y.val)
      map_add' := by
        intro u v
        change trace top (x.val * (u.val + v.val)) = _
        rw [mul_add, map_add]
      map_smul' := by
        intro c y
        change trace top (x.val * (c • y.val)) = _
        rw [mul_smul_comm, map_smul]
        rfl }
  map_add' := by intro x y; ext z; simp [add_mul]
  map_smul' := by
    intro c x
    ext z
    change trace top ((c • x.val) * z.val) = c • trace top (x.val * z.val)
    rw [smul_mul_assoc, map_smul]

@[simp] theorem quotientPairing_apply {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ)
    (x : grade top r) (z : grade top (d-r)) :
    (quotientPairing top r) x z = trace top (x.val * z.val) := rfl

theorem quotientPairing_injective {d : ℕ} (top : H σ K d →ₗ[K] V) (r : ℕ) :
    Function.Injective (quotientPairing top r) := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩ same
  obtain ⟨p,hp,rfl⟩ := hu
  obtain ⟨q,hq,rfl⟩ := hv
  have annihilates : p-q ∈ apolarIdeal top := by
    apply (apolar_mem_iff_complement top (Submodule.sub_mem _ hp hq)).mpr
    intro z
    let z' : grade top (d-r) := ⟨quotientMap top z,⟨z,z.property,rfl⟩⟩
    have eq := DFunLike.congr_fun same z'
    change trace top (quotientMap top p * quotientMap top z) =
      trace top (quotientMap top q * quotientMap top z) at eq
    rw [← map_mul, ← map_mul, trace_quotientMap, trace_quotientMap] at eq
    rw [sub_mul, map_sub, eq, sub_self]
  have dead := (quotientMap_zero_iff top _).mpr annihilates
  rw [map_sub, sub_eq_zero] at dead
  exact Subtype.ext dead

def topMul {d r : ℕ} (top : H σ K d →ₗ[K] V) (within : r ≤ d) :
    grade top r →ₗ[K] (grade top (d-r) →ₗ[K] grade top d) where
  toFun x :=
    { toFun := fun y => ⟨x.val * y.val, by
        simpa only [show r+(d-r)=d by omega] using
          (grade_mul top r (d-r) (Submodule.mul_mem_mul x.property y.property))⟩
      map_add' := by intro u v; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c y; apply Subtype.ext; simp [mul_smul_comm] }
  map_add' := by
    intro x y
    ext z
    simp [add_mul]
  map_smul' := by
    intro c x
    ext z
    simp [smul_mul_assoc]

@[simp] theorem topMul_apply {d r : ℕ} (top : H σ K d →ₗ[K] V) (within : r ≤ d)
    (x : grade top r) (z : grade top (d-r)) :
    ((topMul top within) x z).val = x.val * z.val := rfl

theorem topMul_injective {d r : ℕ} (top : H σ K d →ₗ[K] V) (within : r ≤ d) :
    Function.Injective (topMul top within) := by
  intro x y same
  apply quotientPairing_injective top r
  ext z
  rw [quotientPairing_apply, quotientPairing_apply]
  have eq := DFunLike.congr_fun same z
  have eq' := congrArg (fun w : grade top d => trace top w.val) eq
  rw [topMul_apply, topMul_apply] at eq'
  exact eq'

def traceTop {d : ℕ} (top : H σ K d →ₗ[K] V) : grade top d →ₗ[K] V :=
  (trace top).domRestrict (grade top d)

theorem traceTop_injective {d : ℕ} (top : H σ K d →ₗ[K] V) :
    Function.Injective (traceTop top) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ same
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  apply Subtype.ext
  have htop : top ⟨p,hp⟩ = top ⟨q,hq⟩ := by
    change extendTop top (p : MvPolynomial σ K) = extendTop top (q : MvPolynomial σ K) at same
    simpa only [extendTop_at_top top ⟨p,hp⟩, extendTop_at_top top ⟨q,hq⟩] using same
  have hmem : (p-q : MvPolynomial σ K) ∈ apolarIdeal top := by
    have hmem' : (⟨p,hp⟩ - ⟨q,hq⟩ : H σ K d) ∈
        ((apolarIdeal top).restrictScalars K).comap (H σ K d).subtype := by
      rw [← top_ker top, LinearMap.mem_ker, map_sub, htop, sub_self]
    exact hmem'
  have dead := (quotientMap_zero_iff top (p-q)).mpr hmem
  rw [map_sub, sub_eq_zero] at dead
  exact dead

theorem traceTop_surjective {d : ℕ} (top : H σ K d →ₗ[K] V)
    (surjective : Function.Surjective top) : Function.Surjective (traceTop top) := by
  intro v
  obtain ⟨p,hp⟩ := surjective v
  refine ⟨⟨quotientMap top p, ⟨p,p.property,rfl⟩⟩, ?_⟩
  change extendTop top (p : MvPolynomial σ K) = v
  rwa [extendTop_at_top]

def traceTopEquiv {d : ℕ} (top : H σ K d →ₗ[K] V)
    (surjective : Function.Surjective top) : grade top d ≃ₗ[K] V :=
  LinearEquiv.ofBijective (traceTop top) ⟨traceTop_injective top, traceTop_surjective top surjective⟩

end

end KiwiLean.S0410.VectorAlgebra
