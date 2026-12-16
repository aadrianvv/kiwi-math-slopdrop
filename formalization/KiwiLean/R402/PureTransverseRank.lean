import KiwiLean.R402.ChartJetFiltration
import KiwiLean.R402.BinaryPowerEvaluation
import KiwiLean.R402.BinaryApolarProfile

/-!
# The actual baseline transverse rank

On rank-one directions the test separates into an evaluated binary
degree-n form in w and a pure-power evaluation of a complementary
apolar contraction in ξ. Both factors have independent bases. Their
products stay independent, because the two evaluations are in distinct
variables. Lift the separated family back to the actual n-th
directional coefficient layer, using the exact transverse test.
-/

namespace KiwiLean.R402.PureTransverseRank

open scoped BigOperators
open Module MvPolynomial
open R401.ApolarTrace R401.ApolarAlgebra R401.InverseSystemQuotient R401.GenericRankOpen
open R402.ApolarChartFamily R402.GrassmannianSquareZero R402.PolynomialOpenSpan
open R402.GraphBinaryRestriction R402.BinaryPowerEvaluation R402.BinaryApolarProfile R402.NormalizedHilbert
open R402.TransverseSubstitution R402.TransverseCoefficients R402.ChartJetFiltration

noncomputable section

variable {K : Type*} [Field K]

/-- Independence of separated functions in genuinely independent variables. -/
theorem separated_independent {X Y I J : Type*} [Fintype I] [Fintype J]
    (f : I → X → K) (g : J → Y → K)
    (If : LinearIndependent K f) (Ig : LinearIndependent K g) :
    LinearIndependent K (fun z : I × J => fun u : X × Y => f z.1 u.1 * g z.2 u.2) := by
  classical
  rw [Fintype.linearIndependent_iff] at If Ig ⊢
  intro c vanish z
  have fiber (y : Y) : ∑ i, (∑ j, c (i,j) * g j y) • f i = 0 := by
    funext x
    have eq := congrFun vanish (x,y)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at eq ⊢
    rw [Fintype.sum_prod_type] at eq
    calc
      (∑ i, (∑ j, c (i,j)*g j y) * f i x) = ∑ i, ∑ j, c (i,j)*(f i x*g j y) := by
        simp only [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
      _ = 0 := eq
  have vanishesSecond : ∑ j, c (z.1,j) • g j = 0 := by
    funext y
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using If _ (fiber y) z.1
  exact Ig _ vanishesSecond z.2

/-- Evaluation of binary forms as functions is injective over an infinite field. -/
def binaryEvaluation (n : ℕ) : H (Fin 2) K n →ₗ[K] ((Fin 2 → K) → K) where
  toFun f w := MvPolynomial.eval w f.val
  map_add' f g := by funext w; exact map_add (MvPolynomial.eval w) f.val g.val
  map_smul' c f := by
    funext w
    change MvPolynomial.eval w (c • f.val) = c * MvPolynomial.eval w f.val
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul,MvPolynomial.eval_C]

theorem binaryEvaluation_injective [Infinite K] (n : ℕ) :
    Function.Injective (binaryEvaluation (K:=K) n) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro p zero
  apply (Submodule.mem_bot K).mpr
  apply Subtype.ext
  apply zero_of_all_evaluations p.val
  intro w
  exact congrFun (LinearMap.mem_ker.mp zero) w

set_option maxSynthPendingDepth 3 in
/-- A lower dimension bound for any finite-dimensional subspace
containing the pure transverse tests. The independent witnesses used
here all come from these tests, not from other elements of a jet layer. -/
theorem pure_transverse_rank_of_contains [Infinite K] {k n : ℕ}
    (F : H (Fin 2) K k →ₗ[K] K) (within : n≤k)
    (char : ∀ r, 0 < r → r ≤ n → (r : K) ≠ 0)
    (B : Submodule K ((Chart → K) → K)) [FiniteDimensional K B]
    (contains : ∀ (h : H (Fin 2) K (k-n)) (q : H (Fin 2) K n),
      (fun A => F (binaryTest within A h q)) ∈ B) :
    (n+1)*binaryHilbert F n ≤ finrank K B := by
  classical
  let opposite := k-n
  let r := k-opposite
  have degreeEq : r=n := by dsimp [r,opposite]; omega
  let C := degreePairing F opposite
  let L := C.range
  let _ : FiniteDimensional K (H (Fin 2) K n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K n)
  let _ : FiniteDimensional K (H (Fin 2) K opposite) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (Fin 2) K opposite)
  let eL := Module.finBasis K L
  let eQ := Module.finBasis K (H (Fin 2) K n)
  let I := Fin (finrank K (H (Fin 2) K n))
  let J := Fin (finrank K L)
  have lifts (j : J) : ∃ h : H (Fin 2) K opposite, C h = (eL j).val := (eL j).property
  choose Hlift HliftEq using lifts
  let f : I → (Fin 2 → K) → K := fun i => binaryEvaluation n (eQ i)
  let g : J → (Fin 2 → K) → K := fun j => powerEvaluation K r (eL j).val
  have indepF : LinearIndependent K f := eQ.linearIndependent.map' _
    (LinearMap.ker_eq_bot.mpr (binaryEvaluation_injective n))
  have indepG : LinearIndependent K g := by
    have independent := eL.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype)
    exact independent.map' (powerEvaluation K r)
      (LinearMap.ker_eq_bot.mpr (powerEvaluation_injective K r (fun m pos le => char m pos (le.trans_eq degreeEq))))
  let test : I × J → B := fun z =>
    ⟨fun A => F (binaryTest within A (Hlift z.2) (eQ z.1)),
      contains (Hlift z.2) (eQ z.1)⟩
  let pullback : B →ₗ[K] (((Fin 2 → K) × (Fin 2 → K)) → K) :=
    (LinearMap.funLeft K K (fun u : (Fin 2 → K) × (Fin 2 → K) => rankOneChart u.1 u.2)).comp B.subtype
  have separation : pullback ∘ test = fun z : I × J => fun u : (Fin 2 → K) × (Fin 2 → K) =>
      f z.1 u.1 * g z.2 u.2 := by
    funext z u
    let h := Hlift z.2
    let q := eQ z.1
    change F (binaryTest within (rankOneChart u.1 u.2) h q) = _
    rw [← extendTop_at_top F (binaryTest within (rankOneChart u.1 u.2) h q)]
    change extendTop F (h.val * rightSubstitute (rankOneChart u.1 u.2) q) = _
    rw [rankOne_test_separates u.1 u.2 h q.property,← MvPolynomial.algebraMap_eq,
      ← Algebra.smul_def,map_smul,smul_eq_mul]
    change MvPolynomial.eval u.1 q * extendTop F (h.val * (binaryLinear u.2)^n) =
      MvPolynomial.eval u.1 q * powerEvaluation K r (eL z.2).val u.2
    apply congrArg (fun x => MvPolynomial.eval u.1 q * x)
    rw [← HliftEq]
    change extendTop F (h.val * (binaryLinear u.2)^n) =
      extendTop F (h.val * (binaryLinear u.2)^r)
    rw [degreeEq]
  have budget := (LinearIndependent.of_comp pullback
    (by rw [separation]; exact separated_independent f g indepF indepG)).fintype_card_le_finrank
  have dimQ : finrank K (H (Fin 2) K n) = n+1 := by
    rw [homogeneous_finrank 1 K n,Nat.choose_one_right]
  have dimL : finrank K L = binaryHilbert F n := by
    change finrank K (degreePairing F opposite).range = _
    rw [← apolar_quotientPiece_finrank]
    change binaryHilbert F (k-n) = binaryHilbert F n
    simpa only [binaryHilbert,grade_finrank] using grade_symmetry F within
  change Fintype.card (I × J) ≤ finrank K B at budget
  simpa only [Fintype.card_prod,I,J,Fintype.card_fin,dimQ,dimL] using budget


/-- Just the separated pure-test generators, for combination with
the nonzero determinant-derivative layers. -/
def pureDirectionalSpan {k n : ℕ} (F : H (Fin 2) K k →ₗ[K] K) (within : n≤k) :
    Submodule K ((Chart → K) → K) :=
  Submodule.span K {v | ∃ (h : H (Fin 2) K (k-n)) (q : H (Fin 2) K n),
    v = fun A => F (binaryTest within A h q)}

variable {d : ℕ} {ι : Type*} [Fintype ι]

private theorem actualJet_finite (top : H Vars K d →ₗ[K] K) (s : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (A₀ : Chart → K) (n : ℕ) :
    FiniteDimensional K (jetSpace (ambientTracePolynomial top s e P) A₀ n) := by
  let T := ambientTracePolynomial top s e P
  let _ : FiniteDimensional K (H Vars K (d-s)) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Vars K (d-s))
  let lower := (jetCoefficient T A₀ n).domRestrict (lowerTests T A₀ n)
  have lowerRange : lower.range = jetSpace T A₀ n := LinearMap.range_domRestrict _ _
  exact lowerRange ▸ (inferInstance : FiniteDimensional K lower.range)

theorem pureDirectionalSpan_le_actual_jetSpace [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) :
    pureDirectionalSpan (binaryInverseForm top s (evaluatedVector e P A₀)) within ≤
      jetSpace (ambientTracePolynomial top s e P) A₀ n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨h,q,rfl⟩
  exact transverseTest_mem_actual_jets top s e P openPoly A₀ baseOnOpen kills within h q

/-- The exact pure span already has the full baseline rank; no mixed
vectors can be counted in this inequality. -/
theorem pure_transverse_span_rank [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) (char : ∀ r, 0 < r → r ≤ n → (r : K) ≠ 0) :
    (n+1) * binaryHilbert (binaryInverseForm top s (evaluatedVector e P A₀)) n ≤
      finrank K (pureDirectionalSpan (binaryInverseForm top s (evaluatedVector e P A₀)) within) := by
  let F := binaryInverseForm top s (evaluatedVector e P A₀)
  let B := jetSpace (ambientTracePolynomial top s e P) A₀ n
  let S := pureDirectionalSpan F within
  let _ : FiniteDimensional K B := actualJet_finite top s e P A₀ n
  have contained : S ≤ B := pureDirectionalSpan_le_actual_jetSpace top s e P openPoly A₀ baseOnOpen kills within
  let _ : FiniteDimensional K S := Module.Finite.of_injective (Submodule.inclusion contained)
    (Submodule.inclusion_injective contained)
  exact pure_transverse_rank_of_contains F within char S
    (fun h q => Submodule.subset_span ⟨h,q,rfl⟩)

/-- For each degree n, the actual pure transverse tests contribute
at least (n+1) times the actual binary apolar Hilbert dimension.
The field-size/characteristic hypotheses enter only through polarization. -/
theorem pure_transverse_rank [Infinite K] (top : H Vars K d →ₗ[K] K) (s : ℕ)
    (e : Basis ι K (AlgebraOf top)) (P : ι → MvPolynomial Chart K)
    (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    {n : ℕ} (within : n ≤ d-s) (char : ∀ r, 0 < r → r ≤ n → (r : K) ≠ 0) :
    (n+1) * binaryHilbert (binaryInverseForm top s (evaluatedVector e P A₀)) n ≤
      finrank K (jetSpace (ambientTracePolynomial top s e P) A₀ n) := by
  let _ := actualJet_finite top s e P A₀ n
  exact (pure_transverse_span_rank top s e P openPoly A₀ baseOnOpen kills within char).trans
    (Submodule.finrank_mono (pureDirectionalSpan_le_actual_jetSpace top s e P openPoly A₀ baseOnOpen kills within))

end

end KiwiLean.R402.PureTransverseRank
