module

public import KiwiLean.R401.PencilHighDegrees

@[expose] public section

/-!
# R401 §4: adding the high and low dimension charges

The perfect pairing is used only through its injectivity on the
image of multiplication by P^h. The already-checked filtration bounds
the low-degree charge. The separately obtained high-degree lower
bound on the base kernel stays an explicit hypothesis.
-/

namespace KiwiLean.R401.PencilCost

open scoped BigOperators PowerSeries
open Module KernelSection PencilFiltration PencilTaylor GradedPencil PencilHighDegrees

variable {K A ι κ : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Pair an ambient coefficient with the fixed source subspace by
multiplication followed by the socle functional. -/
def traceDual (R : Submodule K A) (trace : A →ₗ[K] K) : A →ₗ[K] Module.Dual K R :=
  ((LinearMap.mul K A).compl₂ R.subtype).compr₂ trace

@[simp] theorem traceDual_apply (R : Submodule K A) (trace : A →ₗ[K] K) (a : A) (x : R) :
    traceDual R trace a x = trace (a * x) := rfl

/-- The symmetric form on the fixed degree, induced by multiplication
by P^h and then the trace pairing. -/
def powerPairing (R : Submodule K A) (trace : A →ₗ[K] K) (P : A) (h : ℕ) :
    LinearMap.BilinForm K R :=
  (traceDual R trace).comp ((LinearMap.mulLeft K (P ^ h)).comp R.subtype)

theorem powerPairing_symmetric (R : Submodule K A) (trace : A →ₗ[K] K) (P : A) (h : ℕ) :
    (powerPairing R trace P h).IsSymm := by
  constructor
  intro x y
  change trace (P ^ h * x * y) = trace (P ^ h * y * x)
  congr 1
  ring

private theorem finrank_map_eq_of_injOn {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {S : Submodule K V} (F : V →ₗ[K] W)
    (injective : Set.InjOn F (S : Set V)) : finrank K (S.map F) = finrank K S := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  intro x y eq
  exact Subtype.ext (injective x.property y.property eq)

/-- The only rank identification using the perfect pairing: within the
multiplication image it loses no nonzero vector. -/
theorem powerPairing_ker_dimension [FiniteDimensional K A] (R : Submodule K A)
    (trace : A →ₗ[K] K) (P : A) (h : ℕ)
    (perfectOnImage : Set.InjOn (traceDual R trace)
      (R.map (LinearMap.mulLeft K (P ^ h)) : Set A)) :
    finrank K (powerPairing R trace P h).ker = finrank K (baseKernel K R P h) := by
  have kernel : (powerPairing R trace P h).ker = (baseKernel K R P h).comap R.subtype := by
    ext x
    constructor
    · intro hx
      have zeros : traceDual R trace (P ^ h * x) = traceDual R trace 0 := by
        rw [map_zero]
        exact LinearMap.mem_ker.mp hx
      have member : P ^ h * (x : A) ∈ R.map (LinearMap.mulLeft K (P ^ h)) :=
        ⟨x, x.property, rfl⟩
      have vanishes : P ^ h * (x : A) = 0 := perfectOnImage member (Submodule.zero_mem _) zeros
      exact ⟨x.property, LinearMap.mem_ker.mpr vanishes⟩
    · intro hx
      change (x : A) ∈ baseKernel K R P h at hx
      have dead : P ^ h * (x : A) = 0 := LinearMap.mem_ker.mp hx.2
      apply LinearMap.mem_ker.mpr
      change traceDual R trace (P ^ h * x) = 0
      rw [dead, map_zero]
  have contained : baseKernel K R P h ≤ R := inf_le_left
  rw [kernel, ← Submodule.finrank_map_subtype_eq R, Submodule.map_comap_subtype,
    inf_eq_right.mpr contained]

/-- Combine (7) and (8) with the graded filtration. This is the numerical
cost accounting once the high-degree bound (6) is supplied. -/
theorem pencil_cost_budget_of_genericRank [FiniteDimensional K A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (trace : A →ₗ[K] K) (P X : A) {t h : ℕ} (i high : ℕ)
    (positive : 0 < t) (size : 2 * t ≤ h)
    (rankGood : (fractionMatrix (gradedPencilMatrix e f P X t)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X t) 0).rank)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0)
    (perfectOnImage : Set.InjOn (traceDual R trace)
      (R.map (LinearMap.mulLeft K (P ^ h)) : Set A))
    (highCharge : high ≤ finrank K (baseKernel K R P h)) :
    let Rt := (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ (t - 1)))
    high + 2 * (∑ k ∈ Finset.range (i + 1),
      finrank K (Rt.map (LinearMap.mulLeft K (X ^ (h - t + 1 + k))))) ≤ finrank K R := by
  let L := taylorSpan K R P X t
  let J := L.comap R.subtype
  let B := powerPairing R trace P h
  let p := LinearMap.mulLeft K (P ^ h)
  let d := traceDual R trace
  have source : L ≤ R := taylorSpan_le_source K R P X t
  have JSub : J.map R.subtype = L := by
    change (L.comap R.subtype).map R.subtype = L
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr source]
  have allKernels : L ≤ kernelCoefficientSpan K P X t := by
    apply Submodule.span_mono
    rintro x ⟨u,b,hu,rfl⟩
    exact ⟨u,b,hu.1,rfl⟩
  have isotropic : ∀ x ∈ J, ∀ y ∈ J, B x y = 0 := by
    intro x hx y hy
    have productKilled : P ^ h * (x : A) * (y : A) = 0 :=
      kernelCoefficientSpan_pairwise_killed K P X size (allKernels hx) (allKernels hy)
    change trace (P ^ h * (x : A) * (y : A)) = 0
    rw [productKilled, map_zero]
  have rankB := twice_finrank_map_le_rank_of_pairwise_zero B (powerPairing_symmetric R trace P h) J isotropic
  have JImg : J.map B = (L.map p).map d := by
    change J.map (d.comp (p.comp R.subtype)) = _
    rw [Submodule.map_comp, Submodule.map_comp, JSub]
  have perfectOnL : Set.InjOn d (L.map p : Set A) :=
    perfectOnImage.mono (show (L.map p : Set A) ⊆ R.map p from Submodule.map_mono source)
  have noLoss : finrank K (J.map B) = finrank K (L.map p) := by
    rw [JImg]
    exact finrank_map_eq_of_injOn d perfectOnL
  rw [noLoss] at rankB
  have total := LinearMap.finrank_range_add_finrank_ker B
  have kerDim : finrank K B.ker = finrank K (baseKernel K R P h) :=
    powerPairing_ker_dimension R trace P h perfectOnImage
  rw [kerDim] at total
  have low := filtered_piece_rank_sum_of_genericRank e f P X i positive (by omega) rankGood scalarGood
  change _ ≤ finrank K (L.map p) at low
  dsimp only at ⊢
  omega

/-- The exact numerical cost bound `C(x) ≤ dim R` of (3) and §4 for
the exhibited rank-good pencils and the perfect pairing. Here the
high-degree charge is proved from (4) and the original index reflection,
not provided as a separate inequality. -/
theorem full_pencil_cost_bound [FiniteDimensional K A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (trace : A →ₗ[K] K) (V : Submodule K A) (P X : A) (hX : X ∈ V)
    {i m t h D : ℕ} (positive : 0 < t) (size : 2 * t ≤ h)
    (degree : D + 1 = m + t) (shift : h + i + 1 = D + 1)
    (rankAtEveryStep : ∀ a, t ≤ a → a < h → ∀ Y ∈ V,
      (fractionMatrix (gradedPencilMatrix e f P Y a)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P Y a) 0).rank)
    (scalarStep : ∀ a, t ≤ a → a < h → (a : K) ≠ 0)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0)
    (perfectOnImage : Set.InjOn (traceDual R trace)
      (R.map (LinearMap.mulLeft K (P ^ h)) : Set A)) :
    let x := certificateCounts K R P X t m D
    (∑ l ∈ Finset.Icc 0 D, x l) + (∑ l ∈ Finset.Icc 0 i, x l) ≤ finrank K R := by
  have ht : t < h := by omega
  have transport (a : ℕ) (ha : t ≤ a) (ah : a < h) :
      V * residualImage K R P a ≤ residualImage K R P (a + 1) :=
    residualImage_mul_le_next_of_genericRank K e f V P (by omega)
      (scalarStep a ha ah) (rankAtEveryStep a ha ah)
  have dimension := high_degree_bound K R V P X hX positive ht degree shift transport
  have high : (∑ l ∈ Finset.Icc (i+1) D, certificateCounts K R P X t m D l) ≤
      finrank K (baseKernel K R P h) := dimension.2.2.trans dimension.2.1
  have budget := pencil_cost_budget_of_genericRank e f trace P X i
    (∑ l ∈ Finset.Icc (i+1) D, certificateCounts K R P X t m D l)
    positive size (rankAtEveryStep t le_rfl ht X hX) scalarGood perfectOnImage high
  change _ + 2 * (∑ k ∈ Finset.range (i+1),
    finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (h-t+1+k))))) ≤
      finrank K R at budget
  rw [← exact_low_degree_sum K R P X ht degree shift] at budget
  dsimp only
  rw [cost_sum_split _ (by omega : i ≤ D)]
  exact budget

end KiwiLean.R401.PencilCost
