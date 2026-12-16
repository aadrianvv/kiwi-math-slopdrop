module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Jacobson.Artinian
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.Regular.RegularSequence

public section

/-!
# Linear systems of parameters

A prime containing the generating linear subspace is maximal.
Hence any prime that starts a positive-length chain avoids at
least one generator. Choose a linear parameter outside all
minimal primes of that kind. Every positive-length chain in the
new quotient extends at its head to a strictly longer chain in
the old quotient. Repeat over the actual ideals in the original
algebra; no quotient grading is needed to choose the parameters.
-/

set_option autoImplicit false

namespace KiwiLean.R402.LinearSystemParameters

open Module

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Killing an algebra-generating subspace in a proper quotient leaves
only ground-field scalars. -/
theorem isMaximal_of_contains_generating_subspace (L : Submodule K A)
    (generates : Algebra.adjoin K (L : Set A) = ⊤) (p : Ideal A)
    (proper : p ≠ ⊤) (inside : (L : Set A) ⊆ p) : p.IsMaximal := by
  let q := Ideal.Quotient.mkₐ K p
  have scalar : Algebra.adjoin K (L : Set A) ≤ (⊥ : Subalgebra K (A ⧸ p)).comap q := by
    apply Algebra.adjoin_le
    intro a ha
    change q a ∈ (⊥ : Subalgebra K (A ⧸ p))
    have qzero : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (inside ha)
    rw [qzero]
    exact Subalgebra.zero_mem _
  have surjective : Function.Surjective (algebraMap K (A ⧸ p)) := by
    intro b
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective b
    have all : a ∈ Algebra.adjoin K (L : Set A) := by rw [generates]; exact Algebra.mem_top
    have hb : q a ∈ (⊥ : Subalgebra K (A ⧸ p)) := scalar all
    rw [show q a = b from ha] at hb
    exact Algebra.mem_bot.mp hb
  have : Nontrivial (A ⧸ p) := Ideal.Quotient.nontrivial_iff.mpr proper
  let e := RingEquiv.ofBijective (algebraMap K (A ⧸ p))
    ⟨(algebraMap K (A ⧸ p)).injective, surjective⟩
  exact Ideal.Quotient.maximal_of_isField p (e.symm.toMulEquiv.isField (Field.toIsField K))

variable [Infinite K] [Algebra.FiniteType K A]

/-- Choose a generator simultaneously outside the finite family of minimal
primes which do not contain the whole generating subspace. -/
theorem exists_avoiding_relevant_minimal_primes (L : Submodule K A) (I : Ideal A) :
    ∃ x ∈ L, ∀ p ∈ I.minimalPrimes, ¬ ((L : Set A) ⊆ p) → x ∉ p := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let family : Set (Ideal A) := I.minimalPrimes ∩ {p | ¬ ((L : Set A) ⊆ p)}
  have finite : family.Finite :=
    (I.finite_minimalPrimes_of_isNoetherianRing).subset Set.inter_subset_left
  let _ := finite.fintype
  let sub (p : family) : Submodule K L := (p.val.restrictScalars K).comap L.subtype
  have proper (p : family) : sub p ≠ ⊤ := by
    intro all
    apply p.property.2
    intro x hx
    have inSub : (⟨x, hx⟩ : L) ∈ sub p := by rw [all]; exact Submodule.mem_top
    exact inSub
  obtain ⟨x, avoiding⟩ := Submodule.exists_forall_notMem_of_forall_ne_top sub proper
  refine ⟨x.val, x.property, ?_⟩
  intro p minimal missing
  exact avoiding ⟨p, minimal, missing⟩

/-- One linear cut reduces any positive natural dimension budget by one.
Maximal minimal primes are harmless: they cannot lie under the head
of a nontrivial chain. -/
theorem exists_cut_of_dim_bound (L : Submodule K A)
    (generates : Algebra.adjoin K (L : Set A) = ⊤) (I : Ideal A)
    (n : ℕ) (bound : ringKrullDim (A ⧸ I) ≤ (n+1 : ℕ)) :
    ∃ x ∈ L, ringKrullDim (A ⧸ (I ⊔ Ideal.span {x})) ≤ n := by
  classical
  obtain ⟨x, hx, avoids⟩ := exists_avoiding_relevant_minimal_primes L I
  refine ⟨x, hx, ?_⟩
  let J := I ⊔ Ideal.span {x}
  change ringKrullDim (A ⧸ J) ≤ n
  rw [ringKrullDim_quotient, Order.krullDim]
  refine iSup_le fun l => ?_
  have lengthBound : l.length ≤ n := by
    by_contra! large
    have positive : 0 < l.length := by omega
    let pHead := l.head.val.asIdeal
    let pLast := l.last.val.asIdeal
    have heads : pHead < pLast := l.strictMono
      (show (0 : Fin (l.length+1)) < Fin.last l.length from positive)
    have : pHead.IsPrime := l.head.val.isPrime
    have headOver : J ≤ pHead := l.head.property
    have xHead : x ∈ pHead := headOver
      ((show Ideal.span ({x} : Set A) ≤ J from le_sup_right) (Ideal.subset_span (by simp)))
    obtain ⟨p, pMinimal, below⟩ := Ideal.exists_minimalPrimes_le
      (show I ≤ pHead from le_sup_left.trans headOver)
    have missing : ¬ ((L : Set A) ⊆ p) := by
      intro included
      have max := isMaximal_of_contains_generating_subspace
        L generates p pMinimal.1.1.ne_top included
      have eq : p = pLast := max.eq_of_le l.last.val.isPrime.ne_top (below.trans heads.le)
      rw [eq] at below
      exact (not_le_of_gt heads) below
    have strict : p < pHead := lt_of_le_of_ne below (fun eq =>
      avoids p pMinimal missing (eq.symm ▸ xHead))
    let embed (q : PrimeSpectrum.zeroLocus (R := A) J) :
        PrimeSpectrum.zeroLocus (R := A) I :=
      ⟨q.val, (show I ≤ J from le_sup_left).trans q.property⟩
    have ordered : StrictMono embed := fun _ _ h => h
    let expanded := l.map embed ordered
    let q : PrimeSpectrum.zeroLocus (R := A) I := ⟨⟨p,pMinimal.1.1⟩,pMinimal.1.2⟩
    have prev : q < expanded.head := by
      rw [show expanded.head = embed l.head from LTSeries.head_map l embed ordered]
      exact strict
    let longer : LTSeries (PrimeSpectrum.zeroLocus (R := A) I) := expanded.cons q prev
    have dimBound : Order.krullDim (PrimeSpectrum.zeroLocus (R := A) I) ≤ (n+1 : ℕ) :=
      (ringKrullDim_quotient I) ▸ bound
    have longerBound : (longer.length : WithBot ℕ∞) ≤ (n+1 : ℕ) :=
      (le_iSup (fun t : LTSeries (PrimeSpectrum.zeroLocus (R := A) I) =>
        (t.length : WithBot ℕ∞)) longer).trans dimBound
    have longerNat : longer.length ≤ n+1 := by exact_mod_cast longerBound
    have lengthEq : longer.length = l.length+1 := by simp [longer, expanded]
    omega
  exact_mod_cast lengthBound

/-- Perform precisely n cuts, starting with any old ideal whose quotient
has dimension at most n. The quotient is finite over K at the end. -/
theorem exists_finite_reduction_of_dim_bound (L : Submodule K A)
    (generates : Algebra.adjoin K (L : Set A) = ⊤) (I : Ideal A)
    (n : ℕ) (bound : ringKrullDim (A ⧸ I) ≤ n) :
    ∃ xs : List A, xs.length = n ∧ (∀ x ∈ xs, x ∈ L) ∧
      Module.Finite K (A ⧸ (I ⊔ Ideal.ofList xs)) := by
  induction n generalizing I with
  | zero =>
      refine ⟨[], rfl, by simp, ?_⟩
      rw [Ideal.ofList_nil, sup_bot_eq]
      exact (Module.finite_iff_krullDimLE_zero K (A ⧸ I)).mpr (Ring.krullDimLE_iff.mpr bound)
  | succ n ih =>
      obtain ⟨x, hx, cut⟩ := exists_cut_of_dim_bound L generates I n bound
      obtain ⟨ys, len, members, finite⟩ := ih (I ⊔ Ideal.span {x}) cut
      refine ⟨x::ys, by simp [len], ?_, ?_⟩
      · intro a ha
        rcases List.mem_cons.mp ha with rfl | old
        · exact hx
        · exact members a old
      · have eq : I ⊔ Ideal.ofList (x::ys) = (I ⊔ Ideal.span {x}) ⊔ Ideal.ofList ys := by
          rw [Ideal.ofList_cons, sup_assoc]
        rw [eq]
        exact finite

/-- A nonzero finite-type algebra over a field has a natural-number
Krull dimension, from a finite polynomial presentation. -/
theorem finite_natural_krull_dimension (K : Type*) [Field K] [Algebra K A]
    [Algebra.FiniteType K A] [Nontrivial A] :
    ∃ n : ℕ, ringKrullDim A = n := by
  obtain ⟨m, f, onto⟩ :=
    (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := K) (S := A)).mp inferInstance
  have h : ringKrullDim A ≤ (m : ℕ) := by
    refine (ringKrullDim_le_of_surjective f.toRingHom onto).trans ?_
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field K, zero_add, Nat.card_fin]
  have nonnegative : (0 : WithBot ℕ∞) ≤ ringKrullDim A := ringKrullDim_nonneg_of_nontrivial
  have notBot : ringKrullDim A ≠ ⊥ := by
    intro eq
    rw [eq] at nonnegative
    exact (not_le_of_gt (show (⊥ : WithBot ℕ∞) < 0 from WithBot.bot_lt_coe 0)) nonnegative
  have nontop : (m : WithBot ℕ∞) < ⊤ := WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top m)
  have finite : FiniteRingKrullDim A :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr ⟨notBot, (h.trans_lt nontop).ne⟩
  exact ⟨(LTSeries.longestOf (PrimeSpectrum A)).length, Order.krullDim_eq_length_of_finiteDimensionalOrder⟩

omit [Infinite K] [Algebra.FiniteType K A] in
/-- Under standard generation, the actual degree-one subspace
generates the whole K-algebra, including degree-zero scalars. -/
theorem adjoin_degree_one_eq_top (G : ℕ → Submodule K A) [GradedAlgebra G]
    (generated : ∀ n, G 1 ^ n = G n) :
    Algebra.adjoin K (G 1 : Set A) = ⊤ := by
  classical
  let S := Algebra.adjoin K (G 1 : Set A)
  have degreeOne : G 1 ≤ S.toSubmodule := fun _ hx => Algebra.subset_adjoin hx
  have powers (n : ℕ) : (G 1)^n ≤ S.toSubmodule := by
    induction n with
    | zero =>
      rw [pow_zero]
      intro a ha
      obtain ⟨k, eq⟩ := Submodule.mem_one.mp ha
      rw [← eq]
      exact S.algebraMap_mem k
    | succ n ih =>
      rw [pow_succ]
      exact Submodule.mul_le.mpr fun _ hu _ hv => S.mul_mem (ih hu) (degreeOne hv)
  have grades (n : ℕ) : G n ≤ S.toSubmodule := generated n ▸ powers n
  apply top_unique
  intro x _
  rw [← DirectSum.sum_support_decompose G x]
  exact Submodule.sum_mem S.toSubmodule fun n _ => grades n (DirectSum.decompose G x n).property

/-- Existence of a genuine degree-one system of parameters over an
infinite field, of length equal to Krull dimension. The resulting
quotient is finite-dimensional and is not the zero ring. -/
theorem exists_linear_system_of_parameters [Nontrivial A]
    (G : ℕ → Submodule K A) [GradedAlgebra G] (generated : ∀ n, G 1^n = G n) :
    ∃ xs : List A, ringKrullDim A = xs.length ∧ (∀ x ∈ xs, x ∈ G 1) ∧
      Module.Finite K (A ⧸ Ideal.ofList xs) ∧ Nontrivial (A ⧸ Ideal.ofList xs) := by
  obtain ⟨n, dim⟩ := finite_natural_krull_dimension (A := A) K
  have bound : ringKrullDim (A ⧸ (⊥ : Ideal A)) ≤ n := (ringKrullDim_quotient_le ⊥).trans dim.le
  obtain ⟨xs, length, members, finite⟩ :=
    exists_finite_reduction_of_dim_bound (G 1) (adjoin_degree_one_eq_top G generated) ⊥ n bound
  refine ⟨xs, length ▸ dim, members, ?_, ?_⟩
  · have eq : (⊥ : Ideal A) ⊔ Ideal.ofList xs = Ideal.ofList xs := bot_sup_eq _
    rw [← eq]
    exact finite
  · apply Ideal.Quotient.nontrivial_iff.mpr
    let irrelevant := (HomogeneousIdeal.irrelevant G).toIdeal
    have contained : Ideal.ofList xs ≤ irrelevant := by
      apply Ideal.span_le.mpr
      intro x hx
      exact HomogeneousIdeal.mem_irrelevant_of_mem G (by decide : 0 < 1) (members x hx)
    intro improper
    have oneIn : (1 : A) ∈ Ideal.ofList xs := by rw [improper]; exact Submodule.mem_top
    have oneMem : (1 : A) ∈ irrelevant := contained oneIn
    have oneZero : GradedRing.proj G 0 (1 : A) = 0 := (HomogeneousIdeal.mem_irrelevant_iff G 1).mp oneMem
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same G SetLike.GradedOne.one_mem] at oneZero
    exact one_ne_zero oneZero

end

end KiwiLean.R402.LinearSystemParameters
