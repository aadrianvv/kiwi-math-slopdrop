module

public import KiwiLean.R402.MixedJetDirectionalSurjectivity
public import KiwiLean.R402.MixedJetVandermonde
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# R402 §4: the actual chosen-root projection of the mixed jets

Interpolate the binary test form on the selected support roots only.
Then the r-th determinant isolates the chosen directional coefficient.
Distinct roots are direct summands by rank-one restriction and Vandermonde.
-/

set_option autoImplicit false

open MvPolynomial Finset
open scoped BigOperators

namespace KiwiLean.R402.MixedJetProjection

open MixedJetDifferential

noncomputable section

variable {K : Type*} [Field K]

abbrev Grade (K : Type*) [Field K] (n : ℕ) := homogeneousSubmodule (Fin 2) K n
abbrev RankOneParameters (K : Type*) [Field K] := MvPolynomial (Fin 2) (Binary K)

def rootVector (t : K) : Fin 2 → K := ![1, t]

/-- Values of a degree-d homogeneous binary form can be prescribed on p distinct
finite roots, provided p ≤ d+1. Roots outside this chosen list are not constrained. -/
theorem exists_interpolating_form {p d : ℕ} {t : Fin p → K} (distinct : Function.Injective t)
    (fits : p ≤ d + 1) (values : Fin p → K) :
    ∃ H : Grade K d, ∀ i, eval (rootVector (t i)) H = values i := by
  let f : Polynomial K := Lagrange.interpolate univ t values
  have f_degree : f.natDegree ≤ d := by
    apply Polynomial.natDegree_le_of_degree_le
    have h := Lagrange.degree_interpolate_le (r := values) (s := univ) distinct.injOn
    have p_le : p - 1 ≤ d := by omega
    calc
      f.degree ≤ ((p - 1 : ℕ) : WithBot ℕ) := by simpa only [card_univ, Fintype.card_fin] using h
      _ ≤ (d : WithBot ℕ) := WithBot.coe_mono p_le
  let swap : Fin 2 → Fin 2 := ![1, 0]
  refine ⟨⟨rename swap (f.homogenize d), (Polynomial.isHomogeneous_homogenize f).rename_isHomogeneous⟩,
    ?_⟩
  intro i
  change eval (rootVector (t i)) (rename swap (f.homogenize d)) = values i
  rw [eval_rename]
  have at_node : Polynomial.eval (t i) f = values i :=
    Lagrange.eval_interpolate_at_node values distinct.injOn (mem_univ i)
  have h : aeval (rootVector (t i) ∘ swap) (f.homogenize d) = Polynomial.aeval (t i) f := by
    apply Polynomial.aeval_homogenize_of_eq_one f_degree
    simp [rootVector, swap]
  simpa [aeval_eq_eval, rootVector, swap, Polynomial.aeval_def] using h.trans at_node

private theorem homogeneous_aeval_scale {A : Type*} [CommSemiring A] [Algebra K A]
    {P : Binary K} {l : ℕ} (degree : P.IsHomogeneous l) (a : A) (g : Fin 2 → A) :
    aeval (fun i => a * g i) P = a ^ l * aeval g P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => arg 2; rw [P.as_sum]
  simp only [map_sum, mul_sum]
  apply sum_congr rfl
  intro e he
  have e_degree : e.degree = l := by
    rw [Finsupp.degree_eq_weight_one]
    exact degree (Finsupp.mem_support_iff.mp he)
  simp only [aeval_monomial, Finsupp.prod, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  have e_sum : ∑ i ∈ e.support, e i = l := by
    simpa only [Finsupp.degree_apply] using e_degree
  rw [e_sum]
  ac_rfl

/-- Read the actual rank-one matrix A = w⊗ξ over the polynomial ring in w and ξ. -/
private def rankOneRead : Parameters K →ₐ[K] RankOneParameters K :=
  aeval (fun ij => C (X ij.1) * X ij.2)

private theorem rankOneRead_pullback (t : K) {P : Binary K} {l : ℕ} (degree : P.IsHomogeneous l) :
    rankOneRead (pullback (rootVector t) P) = C P * (X 0 + C (C t) * X 1) ^ l := by
  let scale : RankOneParameters K := X 0 + C (C t) * X 1
  let embedW : Fin 2 → RankOneParameters K := fun i => C (X i)
  have composition :
      (rankOneRead (K := K)).comp (pullback (rootVector t)) = aeval (fun i => scale * embedW i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rankOneRead, pullback, rowLinear, rootVector, scale, embedW]
    ring
  have w_embed : aeval embedW P = C P := by
    let inclusion : Binary K →ₐ[K] RankOneParameters K :=
      IsScalarTower.toAlgHom K (Binary K) (RankOneParameters K)
    have he : aeval embedW = inclusion := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [embedW, inclusion]
    exact DFunLike.congr_fun he P
  change ((rankOneRead (K := K)).comp (pullback (rootVector t))) P = _
  rw [composition, homogeneous_aeval_scale degree, w_embed, mul_comm]

/-- The direct-sum map putting each of the root summands back into the A-polynomial. -/
def sumPullbacks {s l : ℕ} (t : Fin s → K) :
    (Fin s → Grade K l) →ₗ[K] Parameters K where
  toFun q := ∑ i, pullback (rootVector (t i)) (q i)
  map_add' q q' := by
    simp only [Pi.add_apply, Submodule.coe_add, map_add, sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, Submodule.coe_smul, map_smul, smul_sum, RingHom.id_apply]

theorem sumPullbacks_injective [CharZero K] {s l : ℕ} (t : Fin s → K)
    (distinct : Function.Injective t) (fits : s ≤ l + 1) :
    Function.Injective (sumPullbacks (l := l) t) := by
  intro P Q equal
  have restricted := congrArg (rankOneRead (K := K)) equal
  have same : MixedJetVandermonde.rankOneCombination t l (fun i => (P i : Binary K)) =
      MixedJetVandermonde.rankOneCombination t l (fun i => (Q i : Binary K)) := by
    change (∑ i, C (P i : Binary K) * (X 0 + C (C (t i)) * X 1) ^ l) =
      ∑ i, C (Q i : Binary K) * (X 0 + C (C (t i)) * X 1) ^ l
    change rankOneRead (∑ i, pullback (rootVector (t i)) (P i)) =
      rankOneRead (∑ i, pullback (rootVector (t i)) (Q i)) at restricted
    rw [map_sum, map_sum] at restricted
    calc
      _ = ∑ i, rankOneRead (pullback (rootVector (t i)) (P i)) := by
        exact sum_congr rfl fun i _ => (rankOneRead_pullback (t i) (P i).property).symm
      _ = ∑ i, rankOneRead (pullback (rootVector (t i)) (Q i)) := restricted
      _ = _ := by
        exact sum_congr rfl fun i _ => rankOneRead_pullback (t i) (Q i).property
  have equality := MixedJetVandermonde.rankOneCombination_injective fits distinct same
  funext i
  exact Subtype.ext (congrFun equality i)


private theorem directional_pow_homogeneous (v : Fin 2 → K) (r : ℕ)
    {n : ℕ} {Q : Binary K} (degree : Q.IsHomogeneous n) :
    ((directionalDifferential v ^ r) Q).IsHomogeneous (n - r) := by
  induction r with
  | zero => simpa using degree
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply, directional_apply, ← Nat.sub_sub]
    exact (ih.pderiv.C_mul _).add (ih.pderiv.C_mul _)

/-- Equation (9) with the actual finite root and transverse form data. -/
def mixedJet {s d l : ℕ} (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K)
    (r : ℕ) (H : Grade K d) (Q : Grade K (l + r)) : Parameters K :=
  ∑ i, (τ i * eval (rootVector (t i)) H) •
    (pullback (rootVector (t i)) (Q : Binary K) * matrixLinear (forms i) ^ r)

def mixedJetSpan {s : ℕ} (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K)
    (d l r : ℕ) : Submodule K (Parameters K) :=
  Submodule.span K { P | ∃ (H : Grade K d) (Q : Grade K (l + r)), mixedJet t τ forms r H Q = P }

private def differentiatedFamily {s d l : ℕ} (t τ : Fin s → K)
    (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ) (H : Grade K d) (Q : Grade K (l + r)) :
    Fin s → Grade K l :=
  fun i => (τ i * eval (rootVector (t i)) H * (r.factorial : K)) •
    (⟨(directionalDifferential (transverseDirection (rootVector (t i)) (forms i)) ^ r) (Q : Binary K),
      by
        apply (mem_homogeneousSubmodule _ _).mpr
        simpa only [Nat.add_sub_cancel] using
          directional_pow_homogeneous (transverseDirection (rootVector (t i)) (forms i)) r Q.property⟩ :
        Grade K l)

private theorem mixedJet_differentiated {s d l : ℕ} (t τ : Fin s → K)
    (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ) (H : Grade K d) (Q : Grade K (l + r)) :
    (determinantDifferential ^ r) (mixedJet t τ forms r H Q) =
      sumPullbacks t (differentiatedFamily t τ forms r H Q) := by
  simp only [mixedJet, map_sum, map_smul, determinant_power_exact, smul_smul,
    sumPullbacks, LinearMap.coe_mk, AddHom.coe_mk, differentiatedFamily, Submodule.coe_smul]

/-- All coefficient families whose combined pullbacks are in the differentiated span. -/
def survivingFamilies {s : ℕ} (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K)
    (d l r : ℕ) : Submodule K (Fin s → Grade K l) :=
  ((mixedJetSpan t τ forms d l r).map (determinantDifferential ^ r)).comap (sumPullbacks t)

private theorem differentiatedFamily_mem {s d l : ℕ} (t τ : Fin s → K)
    (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ) (H : Grade K d) (Q : Grade K (l + r)) :
    differentiatedFamily t τ forms r H Q ∈ survivingFamilies t τ forms d l r := by
  refine ⟨mixedJet t τ forms r H Q, Submodule.subset_span ?_, mixedJet_differentiated t τ forms r H Q⟩
  exact ⟨H, Q, rfl⟩

/-- Projection onto only the selected roots. No claim is made about coordinates not selected. -/
def projectSelected {s p d l r : ℕ} {t τ : Fin s → K} {forms : Fin s → Fin 2 × Fin 2 → K}
    (chosen : Fin p ↪ Fin s) :
    survivingFamilies t τ forms d l r →ₗ[K] (Fin p → Grade K l) where
  toFun a i := a.val (chosen i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem exists_single_projected [CharZero K] {s p d l r : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (chosen : Fin p ↪ Fin s)
    (distinct : Function.Injective t) (fits : p ≤ d + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0)
    (j : Fin p) (P : Grade K l) :
    ∃ a : survivingFamilies t τ forms d l r, ∀ i, a.val (chosen i) = if i = j then P else 0 := by
  let scalar := τ (chosen j) * (r.factorial : K)
  let values : Fin p → K := fun i => if i = j then scalar⁻¹ else 0
  have scalar_nonzero : scalar ≠ 0 := mul_ne_zero (τ_nonzero _)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))
  obtain ⟨H, hH⟩ := exists_interpolating_form (distinct.comp chosen.injective) fits values
  obtain ⟨Q, Q_degree, hQ⟩ := exists_directional_pow_homogeneous (directions (chosen j)) r P.property
  let Q' : Grade K (l + r) := ⟨Q, Q_degree⟩
  refine ⟨⟨differentiatedFamily t τ forms r H Q', differentiatedFamily_mem t τ forms r H Q'⟩, ?_⟩
  intro i
  have at_i : eval (rootVector (t (chosen i))) H = values i := hH i
  by_cases same : i = j
  · subst i
    rw [ite_eq_left rfl]
    apply Subtype.ext
    change (τ (chosen j) * eval (rootVector (t (chosen j))) H * (r.factorial : K)) •
      (directionalDifferential (transverseDirection (rootVector (t (chosen j))) (forms (chosen j))) ^
        r) Q = (P : Binary K)
    rw [hQ, at_i]
    have hs : values j = scalar⁻¹ := ite_eq_left rfl
    rw [hs, mul_right_comm, show τ (chosen j) * (r.factorial : K) = scalar by rfl,
      mul_inv_cancel₀ scalar_nonzero, one_smul]
  · rw [ite_eq_right same]
    have vanished : values i = 0 := ite_eq_right same
    simp [differentiatedFamily, at_i, vanished]

/-- Arbitrary coefficient families on any p ≤ d+1 chosen roots are attained, while other
roots are allowed to contribute. This is the projection step of Equation (10). -/
theorem projectSelected_surjective [CharZero K] {s p d l r : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (chosen : Fin p ↪ Fin s)
    (distinct : Function.Injective t) (fits : p ≤ d + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0) :
    Function.Surjective (projectSelected (d := d) (l := l) (r := r) (t := t) (τ := τ)
      (forms := forms) chosen) := by
  intro wanted
  choose lift hlift using fun j => exists_single_projected t τ forms chosen distinct fits τ_nonzero
    directions j (wanted j)
  refine ⟨∑ j, lift j, ?_⟩
  funext i
  change (∑ j, lift j).val (chosen i) = wanted i
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [hlift]
  exact sum_eq_single i (fun j _ h => ite_eq_right (Ne.symm h)) (fun h => (h (mem_univ _)).elim)
    |>.trans (ite_eq_left rfl)

private theorem parameters_linear (u : Fin 2 → K) (i : Fin 2) :
    (rowLinear u i).IsHomogeneous 1 :=
  (isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)

private theorem mixedJet_homogeneous {s d l : ℕ} (t τ : Fin s → K)
    (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ) (H : Grade K d) (Q : Grade K (l + r)) :
    (mixedJet t τ forms r H Q).IsHomogeneous (l + r + r) := by
  apply IsHomogeneous.sum
  intro i _
  have pulled : (pullback (rootVector (t i)) (Q : Binary K)).IsHomogeneous (l + r) := by
    simpa only [pullback, one_mul] using
      (show (Q : Binary K).IsHomogeneous (l + r) from Q.property).aeval _
        (parameters_linear (rootVector (t i)))
  have line : (matrixLinear (forms i)).IsHomogeneous 1 :=
    (parameters_linear _ _).add (parameters_linear _ _)
  have powered : (matrixLinear (forms i) ^ r).IsHomogeneous r := by
    simpa only [one_mul] using line.pow r
  exact (homogeneousSubmodule (Fin 2 × Fin 2) K (l + r + r)).smul_mem _ (pulled.mul powered)

theorem mixedJetSpan_finite {s : ℕ} (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K)
    (d l r : ℕ) : Module.Finite K (mixedJetSpan t τ forms d l r) := by
  have h : mixedJetSpan t τ forms d l r ≤ homogeneousSubmodule (Fin 2 × Fin 2) K (l + r + r) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨H, Q, rfl⟩
    exact mixedJet_homogeneous t τ forms r H Q
  let _ : Module.Finite K (homogeneousSubmodule (Fin 2 × Fin 2) K (l + r + r)) :=
    (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg (Fin 2 × Fin 2) K (l + r + r))
  exact Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

private theorem degree_fin_two (e : Fin 2 →₀ ℕ) : e.degree = e 0 + e 1 := by
  change e.sum (fun _ n => n) = _
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

private def degreeIndices (l : ℕ) : {e : Fin 2 →₀ ℕ // e.degree = l} ≃ Fin (l + 1) where
  toFun e := ⟨e.val 0, by have d := (degree_fin_two e.val).symm.trans e.property; omega⟩
  invFun j := ⟨Finsupp.single 0 j.val + Finsupp.single 1 (l - j.val), by
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
    omega⟩
  left_inv e := by
    apply Subtype.ext
    apply Finsupp.ext
    have d := (degree_fin_two e.val).symm.trans e.property
    intro i
    fin_cases i
    · simp
    · change ((Finsupp.single 0 (e.val 0) + Finsupp.single 1 (l - e.val 0) :
        Fin 2 →₀ ℕ) (1 : Fin 2)) = e.val 1
      have h : l - e.val 0 = e.val 1 := by omega
      simpa using h
  right_inv j := by apply Fin.ext; simp

/-- The binary homogeneous grade has exactly l+1 monomials. -/
theorem grade_finrank (l : ℕ) : Module.finrank K (Grade K l) = l + 1 := by
  change Module.finrank K (homogeneousSubmodule (Fin 2) K l) = _
  rw [homogeneousSubmodule_eq_finsupp_supported]
  let e : AddMonoidAlgebra.supported K K {d : Fin 2 →₀ ℕ | d.degree = l} ≃ₗ[K]
      (Fin (l + 1) →₀ K) :=
    AddMonoidAlgebra.supportedEquivFinsupp _ ≪≫ₗ Finsupp.domLCongr (degreeIndices l)
  rw [e.finrank_eq, Module.finrank_finsupp_self, Fintype.card_fin]

/-- Equation (10) for any p chosen roots, including its actual image under D^r. The finite
root data and nonzero directions are exactly the geometry-provided inputs. -/
theorem mixedJet_rank_lower [CharZero K] {s p d l : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ) (chosen : Fin p ↪ Fin s)
    (distinct : Function.Injective t) (h_l : s ≤ l + 1) (h_d : p ≤ d + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0) :
    (l + 1) * p ≤ Module.finrank K ((mixedJetSpan t τ forms d l r).map (determinantDifferential ^ r)) := by
  let target := (mixedJetSpan t τ forms d l r).map (determinantDifferential ^ r)
  let source := survivingFamilies t τ forms d l r
  let _ : Module.Finite K (mixedJetSpan t τ forms d l r) := mixedJetSpan_finite t τ forms d l r
  let _ : Module.Finite K target := Module.Finite.map _ _
  let lift : source →ₗ[K] target := LinearMap.codRestrict target
    ((sumPullbacks (l := l) t).domRestrict source) (fun a => a.property)
  have injective : Function.Injective lift := fun a b h =>
    Subtype.ext (sumPullbacks_injective t distinct h_l (congrArg Subtype.val h))
  let _ : Module.Finite K source := Module.Finite.of_injective lift injective
  have projection := projectSelected_surjective (d := d) (l := l) (r := r) t τ forms chosen
    distinct h_d τ_nonzero directions
  have rangeBound := (projectSelected (t := t) (τ := τ) (forms := forms) (d := d) (l := l)
    (r := r) chosen).finrank_le_finrank_of_surjective projection
  have sourceBound := lift.finrank_le_finrank_of_injective injective
  have size : Module.finrank K (Fin p → Grade K l) = (l + 1) * p := by
    let _ : Module.Finite K (Grade K l) :=
      (Submodule.fg_iff_finiteDimensional _).mp (homogeneousSubmodule_fg (Fin 2) K l)
    rw [Module.finrank_pi_fintype]
    simp [grade_finrank, Nat.mul_comm]
  rw [← size]
  exact rangeBound.trans sourceBound


/-- The manuscript's (l+1) min(s,d+1), taking the first min(s,d+1) roots. -/
theorem equation10 [CharZero K] {s d l : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ)
    (distinct : Function.Injective t) (h_l : s ≤ l + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0) :
    (l + 1) * min s (d + 1) ≤
      Module.finrank K ((mixedJetSpan t τ forms d l r).map (determinantDifferential ^ r)) :=
  mixedJet_rank_lower t τ forms r (Fin.castLEEmb (min_le_left _ _)) distinct h_l
    (min_le_right _ _) τ_nonzero directions

/-- Later determinant powers vanish on the entire span of an earlier mixed stratum. -/
theorem mixedJetSpan_le_ker_of_lt {s : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (d l : ℕ) {earlier later : ℕ}
    (less : earlier < later) :
    mixedJetSpan t τ forms d l earlier ≤ LinearMap.ker (determinantDifferential ^ later) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨H, Q, rfl⟩
  change (determinantDifferential ^ later) (mixedJet t τ forms earlier H Q) = 0
  simp only [mixedJet, map_sum, map_smul, determinant_power_kills _ _ _ less, smul_zero,
    sum_const_zero]

/-- Rank-nullity with a previous span known to lie in the kernel of the probe. -/
theorem finite_rank_add_from_image {V W : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (earlier new : Submodule K V)
    [Module.Finite K (earlier ⊔ new : Submodule K V)] (kills : earlier ≤ LinearMap.ker f) :
    Module.finrank K earlier + Module.finrank K (new.map f) ≤
      Module.finrank K (earlier ⊔ new : Submodule K V) := by
  let all := earlier ⊔ new
  let g : all →ₗ[K] W := f.domRestrict all
  let i : earlier →ₗ[K] all := Submodule.inclusion le_sup_left
  let toKer : earlier →ₗ[K] LinearMap.ker g :=
    LinearMap.codRestrict (LinearMap.ker g) i (fun x => kills x.property)
  have inj : Function.Injective toKer :=
    fun _ _ h => Submodule.inclusion_injective le_sup_left (congrArg Subtype.val h)
  have ker_bound := toKer.finrank_le_finrank_of_injective inj
  have range_bound : Module.finrank K (new.map f) ≤ Module.finrank K (LinearMap.range g) := by
    rw [show g = f.domRestrict all by rfl, LinearMap.range_domRestrict]
    exact Submodule.finrank_mono (Submodule.map_mono le_sup_right)
  have exact_rank := g.finrank_range_add_finrank_ker
  change _ ≤ Module.finrank K all
  omega

/-- The new mixed contribution adds to any finite-dimensional previous span already killed
by D^r. The previous span can contain the pure term and several earlier mixed strata. -/
theorem equation10_additive [CharZero K] {s d l : ℕ}
    (t τ : Fin s → K) (forms : Fin s → Fin 2 × Fin 2 → K) (r : ℕ)
    (previous : Submodule K (Parameters K)) [Module.Finite K previous]
    (kills : previous ≤ LinearMap.ker (determinantDifferential ^ r))
    (distinct : Function.Injective t) (h_l : s ≤ l + 1)
    (τ_nonzero : ∀ i, τ i ≠ 0)
    (directions : ∀ i, transverseDirection (rootVector (t i)) (forms i) ≠ 0) :
    Module.finrank K previous + (l + 1) * min s (d + 1) ≤
      Module.finrank K (previous ⊔ mixedJetSpan t τ forms d l r : Submodule K (Parameters K)) := by
  let _ : Module.Finite K (mixedJetSpan t τ forms d l r) := mixedJetSpan_finite t τ forms d l r
  have new_bound := equation10 (d := d) t τ forms r distinct h_l τ_nonzero directions
  have total_bound := finite_rank_add_from_image (determinantDifferential ^ r) previous
    (mixedJetSpan t τ forms d l r) kills
  omega

end

end KiwiLean.R402.MixedJetProjection
