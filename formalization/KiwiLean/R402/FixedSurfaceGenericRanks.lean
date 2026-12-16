module

public import KiwiLean.R402.FixedSurfaceCutMotion
public import Mathlib.Data.Nat.Find

@[expose] public section

/-!
# R402 §5: simultaneous maximal-rank cut choices

The two-cut argument asks for one regular parameter at which finitely
many multiplication maps all have maximal rank. A witnessed rank at
a point on any affine parameter line is maintained wherever one
explicit polynomial minor is nonzero. Finite intersections of these
line conditions remain nonempty over an infinite field. The argument
is independent of the geometric task of describing which flags give
the needed restrictions and nonzerodivisors.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceGenericRanks

open FixedSurfaceRankDerivative FixedSurfaceCutRanks FixedSurfaceCutMotion
open Finset
open scoped BigOperators Polynomial

noncomputable section

variable {K V E F : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup E] [Module K E] [AddCommGroup F] [Module K F]

/-- A rank witnessed at a point on a polynomial pencil has a polynomial
certificate there and remains at least that large wherever it survives. -/
theorem rankCertificate [Module.Finite K E] (A : ℕ → E →ₗ[K] F) (N : ℕ) (s₀ : K) :
    ∃ p : K[X], p.eval s₀ = 1 ∧ ∀ s, p.eval s ≠ 0 →
      Module.finrank K (specialize A N s₀).range ≤ Module.finrank K (specialize A N s).range := by
  classical
  let R := (specialize A N s₀).range
  let d := Module.finrank K R
  let b := Module.finBasis K R
  obtain ⟨extend, retraction⟩ := R.subtype.exists_leftInverse_of_injective R.ker_subtype
  let read : F →ₗ[K] (Fin d → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Fin d)).toLinearMap.comp (b.repr.toLinearMap.comp extend)
  have axis (j : Fin d) : read (b j).val = Finsupp.single j (1 : K) := by
    have eq := DFunLike.congr_fun retraction (b j)
    change extend (b j).val = b j at eq
    change (fun i => b.repr (extend (b j).val) i) = Finsupp.single j 1
    rw [eq, b.repr_self]
  have represented (i : Fin d) : ∃ u, specialize A N s₀ u = (b i : F) := (b i).property
  choose u hu using represented
  let M : Matrix (Fin d) (Fin d) K[X] := fun i j =>
    ∑ m ∈ range (N + 1), Polynomial.monomial m (read (A m (u j)) i)
  have eval_entry (s : K) (i j : Fin d) :
      (Polynomial.evalRingHom s).mapMatrix M i j = read (specialize A N s (u j)) i := by
    change (M i j).eval s = read (specialize A N s (u j)) i
    simp only [M, specialize, LinearMap.sum_apply, LinearMap.smul_apply,
      Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have atWitness : (Polynomial.evalRingHom s₀).mapMatrix M = 1 := by
    ext i j
    rw [eval_entry, hu, axis, Finsupp.single_apply, Matrix.one_apply]
    simp [eq_comm]
  refine ⟨M.det, ?_, ?_⟩
  · change Polynomial.evalRingHom s₀ M.det = 1
    rw [RingHom.map_det, atWitness, Matrix.det_one]
  intro s nonzero
  have minor_nonzero : ((Polynomial.evalRingHom s).mapMatrix M).det ≠ 0 := by
    rwa [← RingHom.map_det]
  have cols := Matrix.linearIndependent_cols_of_det_ne_zero minor_nonzero
  let counted (i : Fin d) : (specialize A N s).range :=
    ⟨specialize A N s (u i), (specialize A N s).mem_range_self (u i)⟩
  let readRange := read.comp (specialize A N s).range.subtype
  have witness : LinearIndependent K (readRange ∘ counted) := by
    convert cols using 1
    funext j i
    exact (eval_entry s i j).symm
  have rank := (LinearIndependent.of_comp readRange witness).fintype_card_le_finrank
  simpa [d, R] using rank

/-- Each affine line through a valid witness admits a nonzero polynomial
certifying the condition at every parameter where it does not vanish. -/
def CertifiedOnLines (S : Set V) : Prop :=
  ∀ x y : V, ∀ s₀ : K, x + s₀ • y ∈ S →
    ∃ p : K[X], p ≠ 0 ∧ ∀ s, p.eval s ≠ 0 → x + s • y ∈ S

theorem CertifiedOnLines.inter {S T : Set V}
    (sGood : CertifiedOnLines (K := K) S) (tGood : CertifiedOnLines (K := K) T) :
    CertifiedOnLines (K := K) (S ∩ T) := by
  rintro x y s₀ ⟨hx, hy⟩
  obtain ⟨p, pn, hp⟩ := sGood x y s₀ hx
  obtain ⟨q, qn, hq⟩ := tGood x y s₀ hy
  refine ⟨p * q, mul_ne_zero pn qn, fun s h => ?_⟩
  rw [Polynomial.eval_mul] at h
  exact ⟨hp s (left_ne_zero_of_mul h), hq s (right_ne_zero_of_mul h)⟩

/-- Meet two witnessed conditions by moving from the first witness to
the second. Different valid starting parameters are allowed. -/
theorem CertifiedOnLines.inter_nonempty [Infinite K] {S T : Set V}
    (sGood : CertifiedOnLines (K := K) S) (tGood : CertifiedOnLines (K := K) T)
    (sExists : S.Nonempty) (tExists : T.Nonempty) : (S ∩ T).Nonempty := by
  obtain ⟨x, xGood⟩ := sExists
  obtain ⟨z, zGood⟩ := tExists
  let y := z - x
  obtain ⟨p, pn, hp⟩ := sGood x y 0 (by simpa using xGood)
  obtain ⟨q, qn, hq⟩ := tGood x y 1 (by simpa [y] using zGood)
  have point : ∃ s : K, (p * q).eval s ≠ 0 := by
    by_contra! none
    exact mul_ne_zero pn qn (Polynomial.zero_of_eval_zero (p * q) none)
  obtain ⟨s, hs⟩ := point
  rw [Polynomial.eval_mul] at hs
  exact ⟨x + s • y, hp s (left_ne_zero_of_mul hs), hq s (right_ne_zero_of_mul hs)⟩

theorem affine_linear_exclusion (f : V →ₗ[K] K) (a : K) :
    CertifiedOnLines (K := K) {v | f v ≠ a} := by
  intro x y s₀ h₀
  let p := Polynomial.C (f x - a) + Polynomial.X * Polynomial.C (f y)
  have computed (s : K) : p.eval s = f (x + s • y) - a := by
    simp only [p, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      map_add, map_smul, smul_eq_mul]
    abel
  refine ⟨p, fun zero => h₀ (sub_eq_zero.mp ?_), fun s h => ?_⟩
  · have eval := computed s₀
    simpa [zero] using eval.symm
  · rw [computed] at h
    exact sub_ne_zero.mp h

/-- All finitely many witnessed line conditions, and an extra control
condition, hold at a single parameter. -/
theorem exists_in_finite_conditions [Infinite K] {ι : Type*} (indices : Finset ι)
    (S : ι → Set V) (good : ∀ i ∈ indices, CertifiedOnLines (K := K) (S i))
    (witness : ∀ i ∈ indices, (S i).Nonempty)
    (guard : Set V) (guardGood : CertifiedOnLines (K := K) guard) (guardExists : guard.Nonempty) :
    ∃ x ∈ guard, ∀ i ∈ indices, x ∈ S i := by
  classical
  have join (I : Finset ι) (hI : I ⊆ indices) :
      let set := {x | x ∈ guard ∧ ∀ i ∈ I, x ∈ S i}
      CertifiedOnLines (K := K) set ∧ set.Nonempty := by
    induction I using Finset.induction_on with
    | empty =>
      simpa using And.intro guardGood guardExists
    | @insert i I _ ih =>
      have inducted := ih (fun j hj => hI (mem_insert_of_mem hj))
      have h : {x | x ∈ guard ∧ ∀ j ∈ insert i I, x ∈ S j} =
          {x | x ∈ guard ∧ ∀ j ∈ I, x ∈ S j} ∩ S i := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, forall_mem_insert]
        tauto
      rw [h]
      have inIndices := hI (mem_insert_self _ _)
      exact ⟨inducted.1.inter (good i inIndices), inducted.1.inter_nonempty (good i inIndices)
        inducted.2 (witness i inIndices)⟩
  exact (join indices (Subset.rfl)).2

/-- Polynomial dependence along all affine lines of the parameter space. -/
def PolynomialOnLines (family : V → E →ₗ[K] F) : Prop :=
  ∀ x y : V, ∃ A : ℕ → E →ₗ[K] F, ∃ N : ℕ, ∀ s, family (x + s • y) = specialize A N s

/-- Maximality compares with every parameter, not the desired cut inclusion. -/
def RankMaximum (family : V → E →ₗ[K] F) : Set V :=
  {x | ∀ y, Module.finrank K (family y).range ≤ Module.finrank K (family x).range}

omit [Module K V] in
theorem maximum_rank_exists [Module.Finite K E] (family : V → E →ₗ[K] F) :
    (RankMaximum family).Nonempty := by
  classical
  let Q := fun r : ℕ => ∃ x : V, Module.finrank K (family x).range = r
  obtain ⟨x, xRank⟩ := Nat.findGreatest_spec
    ((family 0).finrank_range_le) (show Q (Module.finrank K (family 0).range) from ⟨0, rfl⟩)
  exact ⟨x, fun y => xRank ▸ Nat.le_findGreatest (family y).finrank_range_le
    (show Q (Module.finrank K (family y).range) from ⟨y, rfl⟩)⟩

theorem rankMaximum_certified [Module.Finite K E] {family : V → E →ₗ[K] F}
    (polynomial : PolynomialOnLines family) : CertifiedOnLines (K := K) (RankMaximum family) := by
  intro x y s₀ s₀Max
  obtain ⟨A, N, hA⟩ := polynomial x y
  obtain ⟨p, one, lower⟩ := rankCertificate A N s₀
  refine ⟨p, (fun zero => by simp [zero] at one), fun s nonzero v => ?_⟩
  have preserves := lower s nonzero
  rw [← hA s₀, ← hA s] at preserves
  exact (s₀Max v).trans preserves

section Actual

variable {B : Type*} [CommRing B] [Algebra K B]

/-- The actual cut map before requiring that the parameter be regular. The
source grade is fixed throughout parameter selection. -/
def powerMap (source target : Submodule K B) (j : ℕ) (h : B) :
    source →ₗ[K] B ⧸ target :=
  target.mkQ.comp ((mulLinear (h ^ j)).domRestrict _)

theorem powerMap_polynomial (directions source target : Submodule K B) (j : ℕ) :
    PolynomialOnLines (fun h : directions => powerMap source target j h.val) := by
  intro x y
  let A (m : ℕ) : source →ₗ[K] B ⧸ target :=
    target.mkQ.comp ((mulLinear (y.val ^ m * x.val ^ (j - m) * (j.choose m : B))).domRestrict _)
  refine ⟨A, j, fun s => LinearMap.ext fun v => ?_⟩
  simp only [powerMap, specialize, LinearMap.sum_apply, LinearMap.smul_apply, A,
    LinearMap.comp_apply, LinearMap.domRestrict_apply]
  change target.mkQ ((x.val + s • y.val) ^ j * v.val) =
    ∑ m ∈ range (j + 1), s ^ m • target.mkQ (y.val ^ m * x.val ^ (j - m) * (j.choose m : B) * v.val)
  rw [add_comm x.val (s • y.val), add_pow, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [← map_smul]
  congr 1
  simp only [Algebra.smul_def, mul_pow, map_pow, mul_assoc]

/-- Select one parameter at which all specified graded cut maps have
maximum rank. The extra guard may enforce independently proved
nonzerodivisor and chart conditions. -/
theorem exists_simultaneous_cut_maxima [Infinite K] {ι : Type*} (indices : Finset ι)
    (directions : Submodule K B) (source target : ι → Submodule K B) (power : ι → ℕ)
    (sourceFinite : ∀ i ∈ indices, Module.Finite K (source i))
    (guard : Set directions) (guardGood : CertifiedOnLines (K := K) guard)
    (guardExists : guard.Nonempty) :
    ∃ x ∈ guard, ∀ i ∈ indices, ∀ h : directions,
      Module.finrank K (powerMap (source i) (target i) (power i) h.val).range ≤
        Module.finrank K (powerMap (source i) (target i) (power i) x.val).range := by
  let S (i : ι) := RankMaximum (fun h : directions => powerMap (source i) (target i) (power i) h.val)
  exact exists_in_finite_conditions indices S
    (fun i hi => let _ := sourceFinite i hi; rankMaximum_certified (powerMap_polynomial _ _ _ _))
    (fun i hi => let _ := sourceFinite i hi; maximum_rank_exists _) guard guardGood guardExists

/-- A maximum for the undeformed power maps directly supplies every
affine-direction comparison required by the derivative theorem. -/
theorem cutFamily_maximal_of_rankMaximum {x : B} (data : HomogeneousCut (K := K) x)
    (T : Submodule K B) (l j : ℕ) (directions : Submodule K B)
    (h : directions) (hValue : h.val = x) (d : directions)
    (maximal : h ∈ RankMaximum (fun y : directions =>
      powerMap (data.grade ((l : ℤ) - j)) T j y.val)) :
    ∀ s, Module.finrank K (cutFamily data T l j d.val s).range ≤
      Module.finrank K (cutFamily data T l j d.val 0).range := by
  intro s
  have comparison := maximal (h + s • d)
  change Module.finrank K (powerMap (data.grade ((l : ℤ) - j)) T j (h.val + s • d.val)).range ≤
    Module.finrank K (powerMap (data.grade ((l : ℤ) - j)) T j h.val).range at comparison
  rw [hValue] at comparison
  change Module.finrank K (powerMap (data.grade ((l : ℤ) - j)) T j (x + s • d.val)).range ≤
    Module.finrank K (powerMap (data.grade ((l : ℤ) - j)) T j (x + (0 : K) • d.val)).range
  have plain : x + (0 : K) • d.val = x := by rw [zero_smul, add_zero]
  rw [plain]
  exact comparison

end Actual

end

end KiwiLean.R402.FixedSurfaceGenericRanks
