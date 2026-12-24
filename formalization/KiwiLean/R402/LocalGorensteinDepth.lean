module

public import KiwiLean.R402.DepthZeroSelfInjective
public import KiwiLean.R402.RegularQuotientInjectiveDimension
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.Quotient

/-!
# R402 companion: from finite self-injective dimension to full local depth

One local regular element lowers the Krull dimension by exactly one.
When it also lowers the self-injective dimension bound, induction yields
a full-length regular sequence. The depth-zero stop uses the residue-field
Ext argument, not a Cohen–Macaulay hypothesis.
-/

@[expose] public section

namespace KiwiLean.R402.LocalGorensteinDepth

open CategoryTheory ModuleCat IsLocalRing RingTheory Sequence
open scoped Pointwise

universe u

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

private theorem exists_local_regular_element
    (pos : IsLocalRing.depth (ModuleCat.of R R) ≠ 0) :
    ∃ x : R, x ∈ maximalIdeal R ∧ IsSMulRegular R x := by
  classical
  by_contra notExists
  apply pos
  rw [IsLocalRing.depth_eq_sSup_length_isRegular]
  apply nonpos_iff_eq_zero.mp
  apply sSup_le
  rintro _ ⟨xs, regular, inMax, rfl⟩
  cases xs with
  | nil => exact le_rfl
  | cons x xs =>
    exact (notExists ⟨x, inMax x List.mem_cons_self, (isRegular_cons_iff R x xs).mp regular |>.1⟩).elim

omit [IsNoetherianRing R] in
/-- Lift a regular sequence from the exact principal ring quotient and
prepend the regular element. Lifts are chosen in the maximal ideal. -/
private theorem lift_local_regular_tail (x : R) (inMax : x ∈ maximalIdeal R)
    (regular : IsSMulRegular R x) [IsLocalRing (R ⧸ Ideal.span {x})]
    (ys : List (R ⧸ Ideal.span {x})) (tailRegular : IsRegular (R ⧸ Ideal.span {x}) ys)
    (tailMax : ∀ y ∈ ys, y ∈ maximalIdeal (R ⧸ Ideal.span {x})) :
    ∃ xs : List R, IsRegular R (x :: xs) ∧ (∀ r ∈ x :: xs, r ∈ maximalIdeal R) ∧
      xs.length = ys.length := by
  let I : Ideal R := Ideal.span {x}
  let S := R ⧸ I
  let q : R →+* S := Ideal.Quotient.mk I
  have onto : Function.Surjective q := Ideal.Quotient.mk_surjective
  let _ : IsLocalHom q := IsLocalHom.of_surjective q onto
  obtain ⟨xs, lifts⟩ := List.map_surjective_iff.mpr onto ys
  have identify : I = x • (⊤ : Ideal R) := by
    simp [I, ← Submodule.ideal_span_singleton_smul]
  let e : S ≃ₐ[R] (R ⧸ (x • (⊤ : Ideal R))) := Ideal.quotientEquivAlgOfEq R identify
  have compatible : List.Forall₂
      (fun (a : S) (b : R) => ∀ v : S, e (a • v) = b • e v) (xs.map q) xs := by
    apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_same.mpr
    intro b _ v
    change e ((algebraMap R S b) • v) = b • e v
    rw [algebraMap_smul, map_smul]
  have tail : IsRegular (QuotSMulTop x R) xs :=
    (e.toAddEquiv.isRegular_congr compatible).mp (by rwa [lifts])
  refine ⟨xs, IsRegular.cons regular tail, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | belongs
    · exact inMax
    · have im : q a ∈ ys := lifts ▸ List.mem_map_of_mem (f := q) belongs
      have inLocal := tailMax (q a) im
      change a ∈ Ideal.comap q (maximalIdeal S) at inLocal
      rwa [IsLocalRing.maximalIdeal_comap q] at inLocal
  · rw [← lifts, List.length_map]

/-- The finite self-injective bound supplies a regular sequence of
exactly the Krull dimension. The positive-depth step uses the established
principal-quotient decrease of finite self-injective dimension. -/
theorem exists_full_local_regular_sequence
    (n : ℕ) (bound : HasInjectiveDimensionLE (ModuleCat.of R R) n) :
    ∃ xs : List R, IsRegular R xs ∧ (∀ x ∈ xs, x ∈ maximalIdeal R) ∧
      ringKrullDim R = (xs.length : WithBot ℕ∞) := by
  induction n generalizing R with
  | zero =>
    have injective := (injective_iff_hasInjectiveDimensionLE_zero (ModuleCat.of R R)).mpr bound
    exact ⟨[], IsRegular.nil R R, by simp, by
      simpa using DepthZeroSelfInjective.dimension_zero_of_self_injective injective⟩
  | succ n ih =>
    by_cases zero : IsLocalRing.depth (ModuleCat.of R R) = 0
    · have injective := DepthZeroSelfInjective.self_injective_of_depth_zero zero (n + 1) bound
      exact ⟨[], IsRegular.nil R R, by simp, by
        simpa using DepthZeroSelfInjective.dimension_zero_of_self_injective injective⟩
    obtain ⟨x, inMax, regular⟩ := exists_local_regular_element zero
    let I : Ideal R := Ideal.span {x}
    let S := R ⧸ I
    have proper : I ≠ ⊤ := ne_top_of_le_ne_top
      (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr inMax)
    let _ : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr proper
    let _ : IsLocalRing S := IsLocalRing.of_surjective'
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    let _ : IsNoetherianRing S := isNoetherianRing_of_surjective R S
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have smallerBound : HasInjectiveDimensionLE (ModuleCat.of S S) n :=
      RegularQuotientInjectiveDimension.injectiveDimensionLE_quotient_of_regular
        x regular n bound
    obtain ⟨ys, tailReg, tailMax, dim⟩ := ih (R := S) smallerBound
    obtain ⟨xs, fullReg, fullMax, length⟩ :=
      lift_local_regular_tail x inMax regular ys tailReg tailMax
    refine ⟨x :: xs, fullReg, fullMax, ?_⟩
    have drop := (ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim regular inMax).symm
    change ringKrullDim R = ringKrullDim S + 1 at drop
    simpa only [dim, List.length_cons, length, Nat.cast_add, Nat.cast_one] using drop

/-- Any regular sequence of the full Krull dimension certifies exact
local depth, using the dimension of its nonzero quotients. -/
theorem local_depth_eq_ringKrullDim_of_full_regular_sequence
    (xs : List R) (regular : IsRegular R xs) (inMax : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (dim : ringKrullDim R = (xs.length : WithBot ℕ∞)) :
    ((IsLocalRing.depth (ModuleCat.of R R) : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
  have depthLength : IsLocalRing.depth (ModuleCat.of R R) = (xs.length : ℕ∞) := by
    rw [IsLocalRing.depth_eq_sSup_length_isRegular]
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨ys, ysRegular, _, rfl⟩
      have proper : Ideal.ofList ys ≠ ⊤ := by
        intro eq
        exact ysRegular.top_ne_smul (by simp [eq])
      let _ : Nontrivial (R ⧸ Ideal.ofList ys) := Ideal.Quotient.nontrivial_iff.mpr proper
      have nonnegative := ringKrullDim_nonneg_of_nontrivial (R := R ⧸ Ideal.ofList ys)
      have atMost : (ys.length : WithBot ℕ∞) ≤ (xs.length : WithBot ℕ∞) := calc
        _ = 0 + (ys.length : WithBot ℕ∞) := (zero_add _).symm
        _ ≤ ringKrullDim (R ⧸ Ideal.ofList ys) + ys.length := add_le_add_left nonnegative _
        _ = ringKrullDim R := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular ys ysRegular
        _ = _ := dim
      exact_mod_cast atMost
    · exact le_sSup ⟨xs, regular, inMax, rfl⟩
  rw [depthLength, dim]
  rfl

/-- The exact local Cohen–Macaulay equality needed by the companion
of R402, derived solely from the finite self-injective dimension bound. -/
theorem local_depth_eq_ringKrullDim_of_finite_self_injdim
    (n : ℕ) (bound : HasInjectiveDimensionLE (ModuleCat.of R R) n) :
    ((IsLocalRing.depth (ModuleCat.of R R) : ℕ∞) : WithBot ℕ∞) = ringKrullDim R := by
  obtain ⟨xs, regular, inMax, dim⟩ := exists_full_local_regular_sequence n bound
  exact local_depth_eq_ringKrullDim_of_full_regular_sequence xs regular inMax dim

end KiwiLean.R402.LocalGorensteinDepth
