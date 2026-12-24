module

public import KiwiLean.R401.PencilCost

@[expose] public section

/-!
# R401 §3: the exact gain of the same certificate profile

Let H = D-j. The spaces K_b = P^b U_t V^(H-b) descend, since P is
in the degree-one space V. Their successive images under P^(t-1-b)
measure the gain. Orthogonal pairing with P^t R gives the remaining
dimension inequality in the target grade.
-/

namespace KiwiLean.R401.PencilGain

open scoped BigOperators
open Module Finset KernelSection GradedPencil PencilFiltration PencilHighDegrees PencilCost

noncomputable section

variable (K : Type*) {A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The original descending K_b, with monomial products of the
degree-one space representing the standard graded multiplier piece. -/
def gainSlice (R V : Submodule K A) (P : A) (t H b : ℕ) : Submodule K A :=
  (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ b)) * V ^ (H - b)

private theorem map_mulLeft_product (U W : Submodule K A) (p : A) :
    (U * W).map (LinearMap.mulLeft K p) = U.map (LinearMap.mulLeft K p) * W := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    change p * (x * y) ∈ U.map (LinearMap.mulLeft K p) * W
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) hy
  · apply Submodule.mul_le.mpr
    rintro x ⟨z, hz, rfl⟩ y hy
    change p * z * y ∈ (U * W).map (LinearMap.mulLeft K p)
    rw [mul_assoc]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hz hy)

private theorem map_mulLeft_pow_map (U : Submodule K A) (P : A) (a b : ℕ) :
    (U.map (LinearMap.mulLeft K (P ^ a))).map (LinearMap.mulLeft K (P ^ b)) =
      U.map (LinearMap.mulLeft K (P ^ (a + b))) := by
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change P ^ b * (P ^ a * x) = P ^ (a + b) * x
  rw [pow_add]
  ring

/-- Nestedness uses P itself as one degree-one factor. -/
theorem gainSlice_successor_le (R V : Submodule K A) {P : A} (hP : P ∈ V)
    (t H b : ℕ) (within : b < H) :
    gainSlice K R V P t H (b + 1) ≤ gainSlice K R V P t H b := by
  let U := baseKernel K R P t
  have insertion : U.map (LinearMap.mulLeft K (P ^ (b + 1))) ≤
      U.map (LinearMap.mulLeft K (P ^ b)) * V := by
    rintro x ⟨u, hu, rfl⟩
    have left : P ^ b * u ∈ U.map (LinearMap.mulLeft K (P ^ b)) := ⟨u,hu,rfl⟩
    have h := Submodule.mul_mem_mul left hP
    have reorder : P ^ (b+1) * u = (P ^ b * u) * P := by rw [pow_succ]; ring
    change P ^ (b+1) * u ∈ _
    rwa [reorder]
  change U.map (LinearMap.mulLeft K (P ^ (b+1))) * V ^ (H-(b+1)) ≤
    U.map (LinearMap.mulLeft K (P ^ b)) * V ^ (H-b)
  calc
    _ ≤ (U.map (LinearMap.mulLeft K (P ^ b)) * V) * V ^ (H-(b+1)) := by
      apply Submodule.mul_le.mpr
      exact fun x hx y hy => Submodule.mul_mem_mul (insertion hx) hy
    _ = _ := by rw [mul_assoc, ← pow_succ', show H-(b+1)+1=H-b by omega]

/-- The current filtered image is exactly the source product R_t V^(H-b). -/
theorem gainSlice_image (R V : Submodule K A) (P : A) (t H b : ℕ) (within : b < t) :
    (gainSlice K R V P t H b).map (LinearMap.mulLeft K (P ^ (t - 1 - b))) =
      residualImage K R P t * V ^ (H - b) := by
  rw [gainSlice, map_mulLeft_product, map_mulLeft_pow_map, show b + (t-1-b) = t-1 by omega]
  rfl

/-- The next filtered subspace is killed by the current multiplier. -/
theorem gainSlice_next_killed (R V : Submodule K A) (P : A) (t H b : ℕ) (within : b < t) :
    gainSlice K R V P t H (b+1) ≤ LinearMap.ker (LinearMap.mulLeft K (P ^ (t - 1 - b))) := by
  apply Submodule.mul_le.mpr
  rintro z ⟨u, hu, rfl⟩ w _
  apply LinearMap.mem_ker.mpr
  have dead : P ^ t * u = 0 := LinearMap.mem_ker.mp hu.2
  change P ^ (t-1-b) * (P ^ (b+1) * u * w) = 0
  calc
    _ = P ^ ((t-1-b)+(b+1)) * u * w := by rw [pow_add]; ring
    _ = 0 := by rw [show (t-1-b)+(b+1)=t by omega, dead, zero_mul]

/-- Every surviving product dimension is paid for by the first space K_0. -/
theorem gainSlice_rank_sum [FiniteDimensional K A]
    (R V : Submodule K A) {P : A} (hP : P ∈ V) (t H : ℕ) (enough : t ≤ H) :
    (∑ b ∈ Finset.range t, finrank K (residualImage K R P t * V ^ (H-b))) ≤
      finrank K (gainSlice K R V P t H 0) := by
  have allPrefixes (n : ℕ) (hn : n ≤ t) :
      (∑ b ∈ Finset.range n, finrank K (residualImage K R P t * V ^ (H-b))) +
        finrank K (gainSlice K R V P t H n) ≤ finrank K (gainSlice K R V P t H 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hn' : n < t := by omega
      have nest := gainSlice_successor_le K R V hP t H n (by omega)
      have step := finrank_map_add_le_finrank_sup_of_killed
        (LinearMap.mulLeft K (P ^ (t - 1 - n)))
        (gainSlice K R V P t H (n+1)) (gainSlice K R V P t H n)
        (gainSlice_next_killed K R V P t H n hn')
      rw [sup_eq_right.mpr nest, gainSlice_image K R V P t H n hn'] at step
      have prior := ih (by omega)
      rw [Finset.sum_range_succ]
      omega
  exact (Nat.le_add_right _ _).trans (allPrefixes t le_rfl)

/-- Multiplication by P^t on R loses exactly the dimension of U_t. -/
theorem powerImage_add_kernel_dimension [FiniteDimensional K A]
    (R : Submodule K A) (P : A) (t : ℕ) :
    finrank K (R.map (LinearMap.mulLeft K (P ^ t))) + finrank K (baseKernel K R P t) =
      finrank K R := by
  let F := (LinearMap.mulLeft K (P ^ t)).domRestrict R
  have kernelMap : F.ker.map R.subtype = baseKernel K R P t := by
    ext x
    constructor
    · rintro ⟨⟨x,hx⟩, dead, rfl⟩
      exact ⟨hx, dead⟩
    · intro hx
      exact ⟨⟨x,hx.1⟩, hx.2, rfl⟩
  have kernelSize : finrank K F.ker = finrank K (baseKernel K R P t) := by
    rw [← Submodule.finrank_map_subtype_eq R, kernelMap]
  have rankNullity := LinearMap.finrank_range_add_finrank_ker F
  rw [show F.range = R.map (LinearMap.mulLeft K (P^t)) from LinearMap.range_domRestrict _ _,
    kernelSize] at rankNullity
  exact rankNullity

/-- Before pairing with the socle functional, K_0 already annihilates
the image P^t R by actual multiplication. -/
theorem gainSlice_zero_product (R V : Submodule K A) (P : A) (t H : ℕ) {x y : A}
    (hx : x ∈ gainSlice K R V P t H 0) (hy : y ∈ R.map (LinearMap.mulLeft K (P ^ t))) :
    x * y = 0 := by
  obtain ⟨r, _, rfl⟩ := hy
  have annihilates : gainSlice K R V P t H 0 ≤
      LinearMap.ker (LinearMap.mulLeft K (P ^ t * r)) := by
    apply Submodule.mul_le.mpr
    rintro z ⟨u, hu, rfl⟩ w _
    apply LinearMap.mem_ker.mpr
    have dead : P ^ t * u = 0 := LinearMap.mem_ker.mp hu.2
    change (P ^ t * r) * (P ^ 0 * u * w) = 0
    calc
      _ = (P ^ t * u) * (r * w) := by rw [pow_zero]; ring
      _ = 0 := by rw [dead, zero_mul]
  have h : (P ^ t * r) * x = 0 := LinearMap.mem_ker.mp (annihilates hx)
  exact (mul_comm x (P ^ t * r)).trans h

/-- The exact dimension inequality h_j + q ≥ n + dim K_0. The
target grade must contain P^t R; the trace only needs to be
injective on K_0 when paired with this target grade. -/
theorem gain_pairing_dimension [FiniteDimensional K A]
    (R V J : Submodule K A) (trace : A →ₗ[K] K) (P : A) (t H : ℕ)
    (targetContains : R.map (LinearMap.mulLeft K (P ^ t)) ≤ J)
    (perfectOnGain : Set.InjOn (traceDual J trace) (gainSlice K R V P t H 0 : Set A)) :
    finrank K R + finrank K (gainSlice K R V P t H 0) ≤
      finrank K J + finrank K (baseKernel K R P t) := by
  let L := R.map (LinearMap.mulLeft K (P ^ t))
  let L' := L.comap J.subtype
  let K₀ := gainSlice K R V P t H 0
  let B := traceDual J trace
  have subImage : L'.map J.subtype = L := by
    change (L.comap J.subtype).map J.subtype = L
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr targetContains]
  have sameL : finrank K L' = finrank K L := by
    rw [← Submodule.finrank_map_subtype_eq J, subImage]
  have ann : K₀.map B ≤ L'.dualAnnihilator := by
    rintro z ⟨x,hx,rfl⟩
    apply (Submodule.mem_dualAnnihilator (B x)).mpr
    intro y hy
    change trace (x * (y : A)) = 0
    have productZero : x * (y : A) = 0 :=
      gainSlice_zero_product K R V P t H hx (show (y : A) ∈ L from hy)
    rw [productZero, map_zero]
  have injectiveRestricted : Function.Injective (B.domRestrict K₀) := by
    intro x y eq
    apply Subtype.ext
    exact perfectOnGain x.property y.property eq
  have sameK₀ : finrank K (K₀.map B) = finrank K K₀ := by
    rw [← LinearMap.range_domRestrict]
    exact LinearMap.finrank_range_of_inj injectiveRestricted
  have bound := Submodule.finrank_mono ann
  rw [sameK₀] at bound
  have complement := Subspace.finrank_add_finrank_dualAnnihilator_eq L'
  rw [sameL] at complement
  have total := powerImage_add_kernel_dimension K R P t
  change finrank K L + finrank K (baseKernel K R P t) = finrank K R at total
  change finrank K R + finrank K K₀ ≤ _
  omega

private theorem map_chosen_power_le_product (U V : Submodule K A) {X : A}
    (hX : X ∈ V) (b : ℕ) :
    U.map (LinearMap.mulLeft K (X ^ b)) ≤ U * V ^ b := by
  rintro y ⟨z,hz,rfl⟩
  change X ^ b * z ∈ U * V ^ b
  rw [mul_comm (X ^ b) z]
  exact Submodule.mul_mem_mul hz (Submodule.pow_mem_pow V hX b)

/-- Natural-index identification of the gain's low sum with the filtered
contraction powers. The translation is l=i+1+b. -/
theorem gain_low_degree_sum [FiniteDimensional K A] (R : Submodule K A) (P X : A)
    {i m t D H : ℕ} (enough : t ≤ H) (index : m = H + i + 1) :
    (∑ l ∈ Finset.Icc (i + 1) (i+t), certificateCounts K R P X t m D l) =
      ∑ b ∈ Finset.range t,
        finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (H-b)))) := by
  refine Finset.sum_bij (fun l _ => l-(i+1)) ?_ ?_ ?_ ?_
  · intro l hl
    have bounds := Finset.mem_Icc.mp hl
    exact Finset.mem_range.mpr (by omega)
  · intro l hl l' hl' eq
    have bounds := Finset.mem_Icc.mp hl
    have bounds' := Finset.mem_Icc.mp hl'
    omega
  · intro b hb
    have within := Finset.mem_range.mp hb
    exact ⟨i+1+b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro l hl
    have bounds := Finset.mem_Icc.mp hl
    rw [certificateCounts, ite_eq_left (by omega : l < m), show m-l = H-(l-(i+1)) by omega]

/-- The high-degree part of the same profile is exactly q = dim U_t. -/
theorem gain_high_degree_sum [FiniteDimensional K A] (R : Submodule K A) (P X : A)
    {m t D : ℕ} (mPositive : 0 < m) (positive : 0 < t) (degree : D + 1 = m + t) :
    (∑ l ∈ Finset.Icc m D, certificateCounts K R P X t m D l) = finrank K (baseKernel K R P t) := by
  have h := exact_degree_sum K R P X (i := m-1) positive (by omega : m-1+1 ≤ m) degree
  rw [show m-1+1=m by omega, Finset.Icc_eq_empty_of_lt (by omega : m-1 < m), Finset.sum_empty,
    add_zero] at h
  exact h

/-- For exactly the same certificateCounts as the cost theorem, the
profile's gain covers every drop visible from R to the target grade J.
This is the integer inequality in §3 prior to the independent growth
and realization claims. -/
theorem certificate_gain_bound [FiniteDimensional K A]
    (R V J : Submodule K A) (trace : A →ₗ[K] K) (P X : A) (hP : P ∈ V) (hX : X ∈ V)
    {i m t D H δ : ℕ} (positive : 0 < t) (enough : t ≤ H)
    (degree : D + 1 = m + t) (index : m = H + i + 1)
    (targetContains : R.map (LinearMap.mulLeft K (P ^ t)) ≤ J)
    (perfectOnGain : Set.InjOn (traceDual J trace) (gainSlice K R V P t H 0 : Set A))
    (drop : finrank K J + δ ≤ finrank K R) :
    let x := certificateCounts K R P X t m D
    δ + (∑ l ∈ Finset.Icc (i + 1) (i+t), x l) ≤ (∑ l ∈ Finset.Icc m D, x l) := by
  have low := gain_low_degree_sum K R P X (D := D) enough index
  have high := gain_high_degree_sum K R P X (by omega : 0 < m) positive degree
  have realSlices := gainSlice_rank_sum K R V hP t H enough
  have chosenSum :
      (∑ b ∈ Finset.range t,
        finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ (H-b))))) ≤
      ∑ b ∈ Finset.range t, finrank K (residualImage K R P t * V ^ (H-b)) := by
    apply Finset.sum_le_sum
    intro b _
    exact Submodule.finrank_mono (map_chosen_power_le_product K (residualImage K R P t) V hX (H-b))
  have pairDim := gain_pairing_dimension K R V J trace P t H targetContains perfectOnGain
  dsimp only
  rw [low, high]
  omega

/-- The cost and gain bounds of (3) hold for one and the same sequence.
This is deliberately not a claim of the additional Macaulay growth
condition or of a converse realization. -/
theorem pencil_certificate_cost_and_gain [FiniteDimensional K A]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (trace : A →ₗ[K] K) (V J : Submodule K A) (P X : A) (hP : P ∈ V) (hX : X ∈ V)
    {i m t h D H δ : ℕ} (positive : 0 < t) (size : 2 * t ≤ h)
    (degree : D + 1 = m + t) (shift : h + i + 1 = D + 1) (index : m = H + i + 1)
    (rankAtEveryStep : ∀ a, t ≤ a → a < h → ∀ Y ∈ V,
      (fractionMatrix (gradedPencilMatrix e f P Y a)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P Y a) 0).rank)
    (scalarStep : ∀ a, t ≤ a → a < h → (a : K) ≠ 0)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0)
    (perfectOnCost : Set.InjOn (traceDual R trace)
      (R.map (LinearMap.mulLeft K (P ^ h)) : Set A))
    (targetContains : R.map (LinearMap.mulLeft K (P ^ t)) ≤ J)
    (perfectOnGain : Set.InjOn (traceDual J trace) (gainSlice K R V P t H 0 : Set A))
    (drop : finrank K J + δ ≤ finrank K R) :
    let x := certificateCounts K R P X t m D
    (∑ l ∈ Finset.Icc 0 D, x l) + (∑ l ∈ Finset.Icc 0 i, x l) ≤ finrank K R ∧
      δ + (∑ l ∈ Finset.Icc (i + 1) (i+t), x l) ≤ (∑ l ∈ Finset.Icc m D, x l) := by
  constructor
  · exact full_pencil_cost_bound e f trace V P X hX positive size degree shift
      rankAtEveryStep scalarStep scalarGood perfectOnCost
  · exact certificate_gain_bound K R V J trace P X hP hX positive (by omega)
      degree index targetContains perfectOnGain drop

end

end KiwiLean.R401.PencilGain
