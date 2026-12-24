module

public import KiwiLean.R402.IrrelevantLocalDepth
public import KiwiLean.R402.LinearNoetherNormalization
public import KiwiLean.R402.PolynomialParameterReduction
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.HasGoingUp

/-!
# The homogeneous irrelevant prime has full height

In a finite-dimensional homogeneous quotient, every element with
nonzero constant term acts injectively and therefore invertibly.
Thus any prime containing the linear normalization ideal lies
under the irrelevant ideal. Lift a full chain in the polynomial
ring ending at its origin to the original algebra to prove full
height of the actual irrelevant prime.
-/

@[expose] public section

open Function Module ModuleCat Order RingTheory.Sequence
open scoped Pointwise

namespace KiwiLean.R402.IrrelevantHeight

open CanonicalPolynomialRegular PolynomialParameterReduction
open HomogeneousLocalizationFaithful IrrelevantLocalDepth RegularLinearParameters

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The maximal ideal of a polynomial origin has height the actual
number of coordinates, also when there are none. -/
theorem polynomial_origin_height (n : ℕ) :
    (RingHom.ker (polynomialOrigin K (Fin n)).toRingHom).height = n := by
  let S := P K n
  let p : Ideal S := RingHom.ker (polynomialOrigin K (Fin n)).toRingHom
  let _ : p.IsPrime := RingHom.ker_isPrime _
  let B := Localization.AtPrime p
  let xs := (coordinateList K n).map (algebraMap S B)
  have origin : Ideal.ofList (coordinateList K n) = p := by
    change Ideal.ofList (coordinateList K n) = RingHom.ker (polynomialOrigin K (Fin n)).toRingHom
    rw [ker_polynomialOrigin, Ideal.ofList, MvPolynomial.idealOfVars, coordinateList]
    congr 1
    ext x
    simp [List.mem_ofFn,Set.mem_range]
  have maxim : Ideal.ofList xs = IsLocalRing.maximalIdeal B := by
    rw [show Ideal.ofList xs = (Ideal.ofList (coordinateList K n)).map (algebraMap S B)
      from (Ideal.map_ofList _ _).symm, origin]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal p B
  have weak : IsWeaklyRegular B xs :=
    PolynomialParameterRegularity.weaklyRegular_map_of_flat (A := B) (variables_weaklyRegular K n)
  let _ : Nontrivial (B ⧸ Ideal.ofList xs) :=
    Ideal.Quotient.nontrivial_iff.mpr (maxim.symm ▸ (IsLocalRing.maximalIdeal.isMaximal B).ne_top)
  have len : xs.length = n := by simp [xs,coordinateList]
  have drop := ringKrullDim_quotient_add_length_le xs weak
  rw [len] at drop
  have lower : (n : WithBot ℕ∞) ≤ ringKrullDim B := by
    calc
      (n : WithBot ℕ∞) = 0 + n := (zero_add _).symm
      _ ≤ ringKrullDim (B ⧸ Ideal.ofList xs) + n :=
        add_le_add ringKrullDim_nonneg_of_nontrivial le_rfl
      _ ≤ _ := drop
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p] at lower
  have upper : (p.height : WithBot ℕ∞) ≤ n := by
    have hdim : ringKrullDim S = (n : WithBot ℕ∞) := by
      change ringKrullDim (MvPolynomial (Fin n) K) = _
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field K, zero_add, Nat.card_fin]
    exact hdim ▸ p.height_le_ringKrullDim_of_isPrime
  exact WithBot.coe_inj.mp (le_antisymm upper lower)

variable (G : ℕ → Submodule K A) [GradedAlgebra G]

/-- A prime of a finite homogeneous quotient may not contain a class
with invertible scalar constant term. This only uses finite dimension
and the faithful minimum-degree cancellation, not a reduced quotient. -/
theorem prime_le_irrelevant_of_finite_homogeneous_quotient (connected : G 0 = 1)
    {I : Ideal A} (homogeneous : I.IsHomogeneous G) (finite : Module.Finite K (A ⧸ I))
    {q : Ideal A} (proper : q ≠ ⊤) (contains : I ≤ q) :
    q ≤ irrelevantIdeal G := by
  let _ : Module.Finite K (A ⧸ I) := finite
  intro a hq
  by_contra away
  have nonzero : GradedRing.proj G 0 a ≠ 0 :=
    fun eq => away ((HomogeneousIdeal.mem_irrelevant_iff G a).mpr eq)
  let g : (A ⧸ I) →ₗ[K] (A ⧸ I) := LinearMap.mulLeft K (Ideal.Quotient.mk I a)
  have inj : Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro v zero
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
    have ab : a*b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      change Ideal.Quotient.mk I (a*b) = 0
      exact zero)
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (mem_homogeneousIdeal_of_mul_of_constant_nonzero G connected homogeneous nonzero ab)
  obtain ⟨v, product⟩ := LinearMap.surjective_of_injective inj 1
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective v
  have rel : a*b-1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub]
    change g (Ideal.Quotient.mk I b) - 1 = 0
    rw [product, sub_self])
  have all : (1 : A) ∈ q := by
    simpa only [sub_sub_cancel] using q.sub_mem (q.mul_mem_right b hq) (contains rel)
  exact proper (q.eq_top_iff_one.mpr all)

/-- At literal standard generation the irrelevant ideal is maximal. -/
theorem irrelevant_isMaximal_of_standard [Nontrivial A] (generated : ∀ j, (G 1)^j = G j) :
    (irrelevantIdeal G).IsMaximal := by
  apply LinearSystemParameters.isMaximal_of_contains_generating_subspace
    (G 1) (LinearSystemParameters.adjoin_degree_one_eq_top G generated)
  · exact fun full => by
      have h : (1 : A) ∈ irrelevantIdeal G := full.symm ▸ Submodule.mem_top
      have bad := (HomogeneousIdeal.mem_irrelevant_iff G 1).mp h
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same G SetLike.GradedOne.one_mem] at bad
      exact one_ne_zero bad
  · exact fun a ha => HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < 1) ha

private theorem getLast?_toList {S : Type*} [CommRing S] (l : LTSeries (PrimeSpectrum S)) :
    l.toList.getLast? = some l.last := by
  rw [List.getLast?_eq_some_getLast (by simp [RelSeries.toList]), RelSeries.getLast_toList]

/-- The global Krull dimension is the dimension at the actual homogeneous
irrelevant prime. No Cohen–Macaulay or Gorenstein premise is used. -/
theorem ringKrullDim_local_irrelevant_eq [Infinite K] [Algebra.FiniteType K A] [Nontrivial A]
    [(irrelevantIdeal G).IsPrime] (generated : ∀ j, (G 1)^j = G j) :
    ringKrullDim (LocalRingAtIrrelevant G) = ringKrullDim A := by
  obtain ⟨xs, dim, linear, injective, finite, finiteQ, _⟩ :=
    LinearNoetherNormalization.exists_linear_noether_normalization G generated
  let S := P K xs.length
  let phi : S →ₐ[K] A := parameterMap xs
  let _ : Algebra S A := phi.toRingHom.toAlgebra
  let _ : Module.Finite S A := finite
  let _ : Algebra.IsIntegral S A := inferInstance
  let p : Ideal S := RingHom.ker (polynomialOrigin K (Fin xs.length)).toRingHom
  let _ : p.IsPrime := RingHom.ker_isPrime _
  let m := irrelevantIdeal G
  have pHeight : p.height = (xs.length : ℕ∞) := polynomial_origin_height xs.length
  have pHeight' : Order.height (⟨p,inferInstance⟩ : PrimeSpectrum S) = (xs.length : ℕ∞) :=
    (PrimeSpectrum.height_eq_orderHeight _).symm.trans pHeight
  obtain ⟨l, last, len⟩ := Order.exists_series_of_height_eq_coe _ pHeight'
  have onto := (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral S A)).comap_surjective injective
  obtain ⟨first, firstSpec⟩ := onto l.head
  let _ : first.asIdeal.LiesOver l.head.asIdeal := ⟨(congrArg PrimeSpectrum.asIdeal firstSpec).symm⟩
  obtain ⟨lifted, liftLen, _, trace⟩ := Ideal.exists_ltSeries_of_hasGoingUp l first.asIdeal
  have lastMap : PrimeSpectrum.comap (algebraMap S A) lifted.last = l.last := by
    have h := congrArg List.getLast? trace
    simpa only [List.getLast?_map, getLast?_toList, Option.map_some, Option.some.injEq] using h
  have contraction : lifted.last.asIdeal.comap (algebraMap S A) = p :=
    congrArg PrimeSpectrum.asIdeal (lastMap.trans last)
  have mapping : p.map (algebraMap S A) = Ideal.ofList xs :=
    extended_parameter_origin (K := K) xs
  have harmonic : (Ideal.ofList xs : Ideal A).IsHomogeneous G :=
    Ideal.homogeneous_span G _ fun a ha => ⟨1,linear a ha⟩
  have connected : G 0 = 1 := (generated 0).symm.trans (pow_zero _)
  have upperPrime : lifted.last.asIdeal ≤ m :=
    prime_le_irrelevant_of_finite_homogeneous_quotient G connected harmonic finiteQ
      lifted.last.isPrime.ne_top (mapping ▸ Ideal.map_le_iff_le_comap.mpr contraction.ge)
  have bound : (xs.length : ℕ∞) ≤ m.height := by
    have H : (lifted.length : ℕ∞) ≤ lifted.last.asIdeal.height := by
      rw [PrimeSpectrum.height_eq_orderHeight]
      exact Order.length_le_height_last
    rw [liftLen,len] at H
    exact H.trans (Ideal.height_mono upperPrime)
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  exact le_antisymm (m.height_le_ringKrullDim_of_isPrime) (dim ▸ WithBot.coe_le_coe.mpr bound)

/-- The conventional local Cohen–Macaulay equality at the homogeneous
maximal ideal gives a regular linear system of the global dimension. -/
theorem exists_regular_linear_parameters_of_local_cm [Infinite K] [Algebra.FiniteType K A]
    [Nontrivial A] [(irrelevantIdeal G).IsPrime] (generated : ∀ j, (G 1)^j = G j)
    {d : ℕ} (dimension : ringKrullDim A = d)
    (localCM : (IsLocalRing.depth (ModuleCat.of (LocalRingAtIrrelevant G)
      (LocalRingAtIrrelevant G)) : WithBot ℕ∞) = ringKrullDim (LocalRingAtIrrelevant G)) :
    ∃ xs : List A, xs.length = d ∧ (∀ x ∈ xs, x ∈ G 1) ∧ IsRegular A xs ∧
      Module.Finite K (A ⧸ Ideal.ofList xs) ∧ Nontrivial (A ⧸ Ideal.ofList xs) := by
  rw [ringKrullDim_local_irrelevant_eq G generated, dimension] at localCM
  exact exists_regular_linear_parameters_of_local_depth_ge G generated dimension
    (WithBot.coe_inj.mp localCM).ge

end

end KiwiLean.R402.IrrelevantHeight
