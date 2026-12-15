module

public import KiwiLean.R401.GenericRankOpen

@[expose] public section

/-!
# R401: the normalized cost-and-gain witness from one graded source

The supplied data are the standard graded degree pieces, generation
by degree one, the one-dimensional top, and the complementary trace
pairing. We select one generic P and one normalized generic X and
prove both quantitative inequalities for that same profile.
-/

namespace KiwiLean.R401.PencilNecessity

open scoped BigOperators
open Module KernelSection PencilFiltration PencilHighDegrees PencilCost
  PencilGain GradedPencil PencilNormalization GenericRankOpen PencilTaylor

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Standard graded source data used by the necessity argument.
The trace pairing is injective in each complementary degree. -/
structure GradedSource (K A : Type*) [Field K] [CommRing A] [Algebra K A] (d : ℕ) where
  piece : ℕ → Submodule K A
  piece_mul : ∀ a b, piece a * piece b ≤ piece (a+b)
  generated : ∀ a, piece 1 ^ a = piece a
  top_dimension : finrank K (piece d) = 1
  trace : A →ₗ[K] K
  perfect : ∀ a ≤ d, Set.InjOn (traceDual (piece (d-a)) trace) (piece a : Set A)

/-- The two characteristic cancellations used in the source. -/
structure GoodCharacteristic (K : Type*) [Field K] (d : ℕ) : Prop where
  scalar_nonzero : ∀ a, 0 < a → a ≤ d → (a : K) ≠ 0
  binomial_nonzero : ∀ a b, b ≤ a → a ≤ d →
    (-1 : K) ^ b * (a.choose b : K) ≠ 0

theorem goodCharacteristic_zero [CharZero K] (d : ℕ) : GoodCharacteristic K d := by
  constructor
  · intro a positive _
    exact Nat.cast_ne_zero.mpr positive.ne'
  · intro a b hba _
    exact signed_binomial_nonzero_charZero hba

theorem goodCharacteristic_large {p d : ℕ} [CharP K p] (large : d < p) :
    GoodCharacteristic K d := by
  constructor
  · intro a positive within
    exact ContractionJet.contraction_scalar_nonzero_of_char_gt positive within large
  · intro a b hba within
    exact signed_binomial_nonzero_of_char_gt hba within large

namespace GradedSource

variable {d : ℕ} (S : GradedSource K A d)

/-- Powers of a degree-one element are in exactly the required grade. -/
theorem map_mulPower_le_piece (U : Submodule K A) {P : A} (hP : P ∈ S.piece 1)
    {r : ℕ} (hU : U ≤ S.piece r) (a : ℕ) :
    U.map (LinearMap.mulLeft K (P^a)) ≤ S.piece (r+a) := by
  rintro z ⟨w,hw,rfl⟩
  have hg : P^a ∈ S.piece a := by
    rw [← S.generated]
    exact Submodule.pow_mem_pow _ hP _
  apply S.piece_mul r a
  change P^a * w ∈ S.piece r * S.piece a
  rw [mul_comm (P^a) w]
  exact Submodule.mul_mem_mul (hU hw) hg

theorem residual_le_piece {P : A} (hP : P ∈ S.piece 1) (i a : ℕ) :
    residualImage K (S.piece i) P a ≤ S.piece (i+(a-1)) :=
  S.map_mulPower_le_piece _ hP inf_le_left _

/-- Complementary-degree separation from the perfect trace pairing. -/
theorem residual_top_separates {P : A} (hP : P ∈ S.piece 1) {i a : ℕ}
    (positive : 0 < a) (inside : i+(a-1) ≤ d)
    {u : A} (hu : u ∈ residualImage K (S.piece i) P a) (nu : u ≠ 0) :
    ∃ y ∈ S.piece 1 ^ (d-i+1-a), u*y ≠ 0 := by
  let r := i+(a-1)
  let z := d-r
  have inR : u ∈ S.piece r := S.residual_le_piece hP i a hu
  have pairing : traceDual (S.piece z) S.trace u ≠ 0 := by
    intro dead
    apply nu
    apply S.perfect r inside inR (Submodule.zero_mem _)
    rw [map_zero]
    exact dead
  have choice : ∃ y : S.piece z, traceDual (S.piece z) S.trace u y ≠ 0 := by
    by_contra! contrary
    apply pairing
    apply LinearMap.ext
    intro y
    exact contrary y
  obtain ⟨y, hy⟩ := choice
  refine ⟨(y : A), ?_, ?_⟩
  · rw [S.generated, show d-i+1-a=z by dsimp [z,r]; omega]
    exact y.property
  · intro hz
    apply hy
    rw [traceDual_apply, hz, map_zero]

/-- The source gain subspace lies in the complementary grade. -/
theorem gainSlice_zero_le_piece (i H t : ℕ) (P : A) :
    gainSlice K (S.piece i) (S.piece 1) P t H 0 ≤ S.piece (i+H) := by
  apply Submodule.mul_le.mpr
  rintro z ⟨u,hu,rfl⟩ w hw
  change P^0 * u * w ∈ S.piece (i+H)
  rw [pow_zero, one_mul]
  apply S.piece_mul i H
  have hw' : w ∈ S.piece H := by simpa only [Nat.sub_zero, S.generated] using hw
  exact Submodule.mul_mem_mul hu.1 hw'

end GradedSource

section Witness

variable [Infinite K] [FiniteDimensional K A]
variable {d : ℕ} (S : GradedSource K A d)

def sourceProfile (i j : ℕ) (P X : A) : ℕ → ℕ :=
  certificateCounts K (S.piece i) P X (j-i) (d-j+1) (d-i)

/-- The actual source certificate up to the external growth step.
Both chosen directions are kept so their genericity can be used
by the inverse-system reduction. -/
structure NormalizedPencilWitness (i j δ : ℕ) where
  P : A
  X : A
  p_in_one : P ∈ S.piece 1
  x_in_one : X ∈ S.piece 1
  p_generic : ∀ a ≤ d-2*i, ∀ Y ∈ S.piece 1,
    (fractionMatrix (gradedPencilMatrix (Module.finBasis K A)
      (Module.finBasis K (S.piece i)) P Y a)).rank ≤
    (matrixCoeff (gradedPencilMatrix (Module.finBasis K A)
      (Module.finBasis K (S.piece i)) P Y a) 0).rank
  x_maximal : ∀ a ≤ d-j+2, ∀ Y ∈ S.piece 1,
    finrank K ((residualImage K (S.piece i) P (j-i)).map (LinearMap.mulLeft K (Y^a))) ≤
      finrank K ((residualImage K (S.piece i) P (j-i)).map (LinearMap.mulLeft K (X^a)))
  normalized : sourceProfile S i j P X 0 = 1
  cost : (∑ l ∈ Finset.Icc 0 (d-i), sourceProfile S i j P X l) +
    (∑ l ∈ Finset.Icc 0 i, sourceProfile S i j P X l) ≤ finrank K (S.piece i)
  gain : δ + (∑ l ∈ Finset.Icc (i+1) j, sourceProfile S i j P X l) ≤
    ∑ l ∈ Finset.Icc (d-j+1) (d-i), sourceProfile S i j P X l

/-- Assemble the original graded data, both quantitative inequalities,
and x₀=1, with one choice of each pencil direction. -/
theorem exists_normalized_pencil_witness {i j δ : ℕ}
    (_iPositive : 0 < i) (iBeforeJ : i < j) (firstHalf : 2*j ≤ d)
    (strictDrop : 0 < δ) (drop : finrank K (S.piece j) + δ ≤ finrank K (S.piece i))
    (char : GoodCharacteristic K d) :
    Nonempty (NormalizedPencilWitness S i j δ) := by
  let R := S.piece i
  let V := S.piece 1
  let J := S.piece j
  let e := Module.finBasis K A
  let f := Module.finBasis K R
  let vBasis := Module.finBasis K V
  let t := j-i
  let h := d-2*i
  let m := d-j+1
  let D := d-i
  let H := D-j
  have tpos : 0 < t := by dsimp [t]; omega
  have mpos : 0 < m := by dsimp [m]; omega
  have size : 2*t ≤ h := by dsimp [t,h]; omega
  have degree : D+1=m+t := by dsimp [D,m,t]; omega
  have shift : h+i+1=D+1 := by dsimp [h,D]; omega
  have index : m=H+i+1 := by dsimp [m,H,D]; omega
  have targetIndex : i+t=j := by dsimp [t]; omega
  have costIndex : i+h=d-i := by dsimp [h]; omega
  have gainIndex : i+H=d-j := by dsimp [H,D]; omega
  obtain ⟨pc, _, generic⟩ := exists_basepoint_all_pencil_ranks e f vBasis (Finset.range (h+1))
    (1 : MvPolynomial _ K) one_ne_zero
  let P := coordinatePoint vBasis pc
  have hP : P ∈ V := coordinatePoint_mem vBasis pc
  have rankP (a : ℕ) (ha : a ≤ h) (Y : A) (hY : Y ∈ V) :
      (fractionMatrix (gradedPencilMatrix e f P Y a)).rank ≤
        (matrixCoeff (gradedPencilMatrix e f P Y a) 0).rank :=
    generic a (Finset.mem_range.mpr (Nat.lt_succ_of_le ha)) Y hY
  have traceCost : Set.InjOn (traceDual R S.trace)
      (R.map (LinearMap.mulLeft K (P^h)) : Set A) := by
    have incl : R.map (LinearMap.mulLeft K (P^h)) ≤ S.piece (d-i) := by
      rw [← costIndex]
      exact S.map_mulPower_le_piece R hP le_rfl h
    have perfect := S.perfect (d-i) (Nat.sub_le _ _)
    rw [show d-(d-i)=i by omega] at perfect
    exact perfect.mono incl
  have targetContains : R.map (LinearMap.mulLeft K (P^t)) ≤ J := by
    change _ ≤ S.piece j
    rw [← targetIndex]
    exact S.map_mulPower_le_piece R hP le_rfl t
  have traceGain : Set.InjOn (traceDual J S.trace) (gainSlice K R V P t H 0 : Set A) := by
    have incl : gainSlice K R V P t H 0 ≤ S.piece (d-j) := by
      rw [← gainIndex]
      exact S.gainSlice_zero_le_piece i H t P
    have perfect := S.perfect (d-j) (Nat.sub_le _ _)
    rw [show d-(d-j)=j by omega] at perfect
    exact perfect.mono incl
  have scalarSteps : ∀ a, t ≤ a → a < h → (a : K) ≠ 0 := by
    intro a hat ah
    exact char.scalar_nonzero a (by omega) (by dsimp [h] at ah; omega)
  have early : ∀ a, 0 < a → a < t → V * residualImage K R P a ≤ residualImage K R P (a+1) := by
    intro a pos small
    exact residualImage_mul_le_next_of_genericRank K e f V P pos
      (char.scalar_nonzero a pos (by dsimp [t] at small; omega)) (rankP a (by omega))
  have separates :
      ∀ a ∈ Finset.Icc 1 t, ∀ u ∈ residualImage K R P a,
        u ≠ 0 → ∃ z ∈ V ^ (D+1-a), u*z ≠ 0 := by
    intro a ha u hu nu
    have bounds := Finset.mem_Icc.mp ha
    exact S.residual_top_separates hP bounds.1 (by dsimp [t] at bounds; omega) hu nu
  have Rnonzero : residualImage K R P t ≠ ⊥ :=
    residual_nonzero_from_drop K R V J P tpos (by dsimp [t,D]; omega)
      targetContains (by dsimp [R,J]; omega) early separates
  let Rt := residualImage K R P t
  have topNonzero : Rt * V^m ≠ ⊥ := by
    intro dead
    apply Rnonzero
    apply le_antisymm ?_ bot_le
    intro u hu
    apply (Submodule.mem_bot K).mpr
    by_contra nonzero
    obtain ⟨z,hz,nz⟩ := separates t (Finset.mem_Icc.mpr ⟨tpos,le_rfl⟩) u hu nonzero
    rw [show D+1-t=m by omega] at hz
    have hzProd := Submodule.mul_mem_mul hu hz
    rw [dead] at hzProd
    exact nz ((Submodule.mem_bot K).mp hzProd)
  have topContained : Rt * V^m ≤ S.piece d := by
    have rContained : Rt ≤ S.piece (i+(t-1)) := S.residual_le_piece hP i t
    have xContained : V^m = S.piece m := S.generated m
    have grade := S.piece_mul (i+(t-1)) m
    rw [show i+(t-1)+m=d by dsimp [t,m]; omega] at grade
    apply Submodule.mul_le.mpr
    intro r hr x hx
    apply grade
    exact Submodule.mul_mem_mul (rContained hr) (xContained ▸ hx)
  have normalizationScalars : ∀ a, 0 < a → a ≤ m → (a : K) ≠ 0 := by
    intro a pos am
    exact char.scalar_nonzero a pos (by dsimp [m] at am; omega)
  obtain ⟨X, hX, x0, genericX⟩ := exists_normalized_direction_maximizing_powers e vBasis
    P t m D (Module.finBasis K Rt) (Finset.range (m+2))
    (Finset.mem_range.mpr (by omega)) mpos normalizationScalars topNonzero topContained S.top_dimension
  have signed : ∀ k < i+1, let b := h-t+1+k
      (-1 : K) ^ b * ((t-1+b).choose b : K) ≠ 0 := by
    intro k hk b
    apply char.binomial_nonzero
    · omega
    · dsimp [b,h,t]; omega
  have both := pencil_certificate_cost_and_gain K e f S.trace V J P X hP hX
    tpos size degree shift index (fun a _ ah => rankP a ah.le) scalarSteps signed
    traceCost targetContains traceGain drop
  refine ⟨⟨P,X,hP,hX,rankP,?_,x0,both.1,?_⟩⟩
  · intro a ha Y hY
    exact genericX a (Finset.mem_range.mpr (by dsimp [m]; omega)) Y hY
  · have gain := both.2
    change δ + (∑ l ∈ Finset.Icc (i+1) (i+t), certificateCounts K R P X t m D l) ≤
      ∑ l ∈ Finset.Icc m D, certificateCounts K R P X t m D l at gain
    rw [targetIndex] at gain
    exact gain

end Witness

end

end KiwiLean.R401.PencilNecessity
