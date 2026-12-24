import KiwiLean.R402.PureMixedRankBridge
import KiwiLean.R402.MixedJetRankArithmetic

/-!
# R402 §4: charge every mixed stratum, in increasing determinant order

The roster is indexed by (l,r−1), then partitioned by its actual jet
degree n=l+2r. Inside one degree, later determinant powers kill every
earlier mixed span and the pure span. Across degrees the actual jet
filtration prevents double counting.
-/

set_option autoImplicit false

namespace KiwiLean.R402.MixedStrataStack

open MvPolynomial Finset Module
open scoped BigOperators
open R401.ApolarTrace R401.ApolarAlgebra
open GrassmannianSquareZero ApolarChartFamily GraphBinaryRestriction PolynomialOpenSpan
open ChartJetFiltration MultivariateChartJets BinaryApolarProfile
open MixedJetDifferential MixedJetProjection MixedJetRankArithmetic
open PureJetDeterminantKernel PureMixedRankBridge

noncomputable section

/-- The binary output grade l and the zero-based determinant order r−1. -/
abbrev Stratum := Σ _ : ℕ, ℕ

def order (a : Stratum) : ℕ := a.2 + 1
def jetDegree (a : Stratum) : ℕ := a.1 + 2 * order a
def formDegree (k b s : ℕ) (a : Stratum) : ℕ :=
  k - b + s - jetDegree a - (s - 1) * order a

/-- The exact positive part of the manuscript's (l,r) summation. The last zero
Euclidean remainder is omitted, and only l≥s−1 occurs. -/
def roster (k b s : ℕ) : Finset Stratum :=
  (Ico (s - 1) (k - b)).sigma fun l =>
    (range ((k - b - l) / (s + 1) + 1)).filter fun i => l + (s + 1) * i < k - b

def rosterAt (k b s n : ℕ) : Finset Stratum :=
  (roster k b s).filter (fun a => jetDegree a = n)

def weight (k b s : ℕ) (a : Stratum) : ℕ :=
  (a.1 + 1) * min s (formDegree k b s a + 1)

private def tailWeight (k b s : ℕ) (a : Stratum) : ℕ :=
  (a.1 + 1) * min s (k - b - a.1 - (s + 1) * a.2)

/-- Exact arithmetic admissibility of the manuscript's l≥s−1 and d≥0. -/
theorem mem_roster_iff {k b s : ℕ} (positive : 0 < s) (a : Stratum) :
    a ∈ roster k b s ↔ s ≤ a.1 + 1 ∧ jetDegree a + (s - 1) * order a ≤ k - b + s := by
  have compatible := stratum_degree_width (M := k - b) (s := s) (l := a.1) (i := a.2) positive
  change ((_ + _ ≤ _) ↔ _) ∧ _ at compatible
  rw [roster, mem_sigma, mem_Ico, mem_filter]
  constructor
  · rintro ⟨⟨lo, _⟩, _, hi⟩
    exact ⟨by omega, compatible.1.mpr hi⟩
  · rintro ⟨lo, wide⟩
    have hi := compatible.1.mp wide
    have within := positive_stratum_is_in_tail (s := s) (m := k - b - a.1) (i := a.2) (by omega)
    exact ⟨⟨by omega, by omega⟩, within, hi⟩

theorem roster_jetDegree_le {k b s : ℕ} (positive : 0 < s) (roots : s ≤ b)
    {a : Stratum} (member : a ∈ roster k b s) : jetDegree a ≤ k := by
  have hi := (mem_filter.mp (mem_sigma.mp member).2).2
  exact mixed_index_le positive roots hi

/-- For an admissible row, the actual d+1 agrees with the summand in the tail. -/
theorem formDegree_width {k b s : ℕ} (positive : 0 < s) {a : Stratum} (member : a ∈ roster k b s) :
    formDegree k b s a + 1 = k - b - a.1 - (s + 1) * a.2 := by
  exact (stratum_degree_width (M := k - b) (s := s) (l := a.1) (i := a.2) positive).2
    ((mem_roster_iff positive a).mp member).2

private theorem tailWeight_sum_eq (k b s : ℕ) :
    (∑ a ∈ roster k b s, tailWeight k b s a) = mixedTailRank (k - b) s := by
  rw [roster, Finset.sum_sigma, mixedTailRank]
  apply sum_congr rfl
  intro l _
  simp only [tailWeight, stratumTail, mul_sum, sum_filter]
  apply sum_congr rfl
  intro i _
  split_ifs with hi
  · rfl
  · have hz : k - b - l - (s + 1) * i = 0 := by omega
    simp [hz]

/-- The exact sum charged to actual jet layers is the manuscript's S₁:
partition the positive (l,r−1) roster by its jet degree, then restore zero tail terms. -/
theorem roster_weight_sum_eq_S1 {k b s : ℕ} (positive : 0 < s) (roots : s ≤ b) :
    (∑ n ∈ range (k + 1), ∑ a ∈ rosterAt k b s n, weight k b s a) = mixedTailRank (k - b) s := by
  have maps : ∀ a ∈ roster k b s, jetDegree a ∈ range (k + 1) :=
    fun _ ha => mem_range.mpr (Nat.lt_succ_of_le (roster_jetDegree_le positive roots ha))
  calc
    _ = ∑ a ∈ roster k b s, weight k b s a :=
      sum_fiberwise_of_maps_to maps _
    _ = ∑ a ∈ roster k b s, tailWeight k b s a := by
      apply sum_congr rfl
      intro a ha
      simp only [weight, tailWeight, formDegree_width positive ha]
    _ = _ := tailWeight_sum_eq k b s


/-- The exact degree of the literal ambient Eq.(8) test for every roster member.
The multiplicity of root j is m_j+1, and P has degree b−sum_j(m_j+1). -/
theorem roster_ambient_grade {k b s : ℕ} (positive : 0 < s) {a : Stratum} (member : a ∈ roster k b s)
    (m : Fin s → ℕ) (total_le : (∑ j, (m j + 1)) ≤ b) :
    formDegree k b s a + (a.1 + order a) + (b - ∑ j, (m j + 1)) +
      ∑ j, (order a + m j) = k := by
  have total : (∑ j, (m j + 1)) = (∑ j, m j) + s := by
    simp [sum_add_distrib]
  have allFactors : (∑ j, (order a + m j)) = s * order a + ∑ j, m j := by
    simp [sum_add_distrib]
  have split : s * order a = (s - 1) * order a + order a := calc
    _ = (s - 1 + 1) * order a := by rw [show s - 1 + 1 = s by omega]
    _ = _ := by rw [Nat.add_mul, one_mul]
  have within := ((mem_roster_iff positive a).mp member).2
  have notEmpty := (mem_Ico.mp (mem_sigma.mp member).1).2
  have b_le : b ≤ k := by omega
  rw [total] at total_le
  rw [total, allFactors, split, formDegree]
  unfold jetDegree at within ⊢
  omega

section Rank

variable {K : Type*} [Field K]

/-- Finite rank additivity ordered by the probe index. The previous and new
subspaces lie in a common finite-dimensional pool; all prior layers are killed. -/
theorem finite_rank_stack {I V W : Type*} [DecidableEq I] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (priority : I → ℕ) (selected : Finset I)
    (base pool : Submodule K V) [Module.Finite K pool] (baseIn : base ≤ pool)
    (layer : I → Submodule K V) (probe : I → V →ₗ[K] W) (charge : I → ℕ)
    (priority_unique : Set.InjOn priority selected)
    (layerIn : ∀ i ∈ selected, layer i ≤ pool)
    (killsBase : ∀ i ∈ selected, base ≤ LinearMap.ker (probe i))
    (killsPrevious : ∀ i ∈ selected, ∀ j ∈ selected, priority i < priority j →
      layer i ≤ LinearMap.ker (probe j))
    (chargeBound : ∀ i ∈ selected, charge i ≤ Module.finrank K ((layer i).map (probe i))) :
    Module.finrank K base + ∑ i ∈ selected, charge i ≤
      Module.finrank K (base ⊔ selected.sup layer : Submodule K V) := by
  revert priority_unique layerIn killsBase killsPrevious chargeBound
  induction selected using Finset.induction_on_max_value priority with
  | empty =>
    intro _ _ _ _ _
    have sup_eq : base ⊔ (∅ : Finset I).sup layer = base := sup_bot_eq _
    rw [sum_empty, add_zero, sup_eq]
  | insert a earlier absent ordered ih =>
    intro unique inPool baseZero priorZero lower
    let previous := base ⊔ earlier.sup layer
    have aMember : a ∈ insert a earlier := mem_insert_self _ _
    have liftMem (i : I) (hi : i ∈ earlier) : i ∈ insert a earlier := mem_insert_of_mem hi
    have earlierIn : previous ≤ pool := sup_le baseIn
      (Finset.sup_le_iff.mpr fun i hi => inPool i (liftMem i hi))
    have totalIn : previous ⊔ layer a ≤ pool := sup_le earlierIn (inPool a aMember)
    let _ : Module.Finite K (previous ⊔ layer a : Submodule K V) :=
      Module.Finite.of_injective (Submodule.inclusion totalIn) (Submodule.inclusion_injective totalIn)
    have extinguished : previous ≤ LinearMap.ker (probe a) := sup_le (baseZero a aMember)
      (Finset.sup_le_iff.mpr fun i hi =>
        priorZero i (liftMem i hi) a aMember
          ((ordered i hi).lt_of_ne fun eq => absent ((unique (liftMem i hi) aMember eq) ▸ hi)))
    have addition := finite_rank_add_from_image (probe a) previous (layer a) extinguished
    have old := ih (fun _ hi _ hj => unique (liftMem _ hi) (liftMem _ hj))
      (fun i hi => inPool i (liftMem i hi)) (fun i hi => baseZero i (liftMem i hi))
      (fun i hi j hj => priorZero i (liftMem i hi) j (liftMem j hj)) (fun i hi => lower i (liftMem i hi))
    change _ ≤ Module.finrank K previous at old
    rw [sum_insert absent, sup_insert, sup_comm (layer a), ← sup_assoc]
    change _ ≤ Module.finrank K (previous ⊔ layer a : Submodule K V)
    have new := lower a aMember
    omega

private theorem order_injOn_rosterAt (k b s n : ℕ) : Set.InjOn order (rosterAt k b s n) := by
  intro a ha b' hb eq
  have sameA := (mem_filter.mp ha).2
  have sameB := (mem_filter.mp hb).2
  rcases a with ⟨l, i⟩
  rcases b' with ⟨l', i'⟩
  dsimp [jetDegree, order] at eq sameA sameB
  have indices : i = i' := by omega
  have degrees : l = l' := by omega
  subst i'
  subst l'
  rfl

/-- At a fixed n, every admissible mixed stratum adds rank on top of the given pure span.
All actual inclusions and orders are explicit. -/
theorem mixedStrata_at_degree_rank [CharZero K] {k b s n : ℕ} (positive : 0 < s)
    (t : Fin s → K) (τ : Stratum → Fin s → K) (forms : Stratum → Fin s → Fin 2 × Fin 2 → K)
    (distinct : Function.Injective t)
    (base pool : Submodule K (Parameters K)) [Module.Finite K pool] (baseIn : base ≤ pool)
    (pureKilled : ∀ r, 0 < r → base ≤ LinearMap.ker (determinantDifferential ^ r))
    (mixedIn : ∀ a ∈ rosterAt k b s n,
      mixedJetSpan t (τ a) (forms a) (formDegree k b s a) a.1 (order a) ≤ pool)
    (τ_nonzero : ∀ a ∈ rosterAt k b s n, ∀ j, τ a j ≠ 0)
    (directions : ∀ a ∈ rosterAt k b s n, ∀ j,
      transverseDirection (rootVector (t j)) (forms a j) ≠ 0) :
    Module.finrank K base + ∑ a ∈ rosterAt k b s n, weight k b s a ≤ Module.finrank K pool := by
  let layer := fun a : Stratum => mixedJetSpan t (τ a) (forms a) (formDegree k b s a) a.1 (order a)
  have ranks := finite_rank_stack order (rosterAt k b s n) base pool baseIn layer
    (fun a => determinantDifferential ^ order a) (weight k b s) (order_injOn_rosterAt k b s n) mixedIn
    (fun a _ => pureKilled (order a) (Nat.succ_pos _))
    (fun a _ c _ less => mixedJetSpan_le_ker_of_lt t (τ a) (forms a) (formDegree k b s a) a.1 less)
    (fun a ha => equation10 t (τ a) (forms a) (order a) distinct
      ((mem_roster_iff positive a).mp (mem_filter.mp ha).1).1 (τ_nonzero a ha) (directions a ha))
  have h : base ⊔ (rosterAt k b s n).sup layer ≤ pool := sup_le baseIn
    (Finset.sup_le_iff.mpr mixedIn)
  exact ranks.trans (Submodule.finrank_mono h)


/-- Charge the full pure count plus the literal manuscript S₁ to the rank of the
original ambient trace family. This uses all actual B_n inclusions and no free rank
premise for the mixed spans. The geometric construction of those inclusions is separate. -/
theorem actual_pure_mixed_total_rank_lower [CharZero K] {D roots b : ℕ} {ι : Type*} [Fintype ι]
    (top : H Vars K D →ₗ[K] K) (cut : ℕ) (e : Basis ι K (AlgebraOf top))
    (P : ι → MvPolynomial Chart K) (openPoly : MvPolynomial Chart K) (A₀ : Chart → K)
    (baseOnOpen : MvPolynomial.eval A₀ openPoly ≠ 0)
    (kills : ∀ x : Chart → K, MvPolynomial.eval x openPoly ≠ 0 →
      ∀ j, evaluatedVector e P x * chartForms top (annihilatorForm x j) = 0)
    (positive : 0 < roots) (root_bound : roots ≤ b)
    (t : Fin roots → K) (τ : Stratum → Fin roots → K)
    (forms : Stratum → Fin roots → Fin 2 × Fin 2 → K) (distinct : Function.Injective t)
    (mixedIn : ∀ a ∈ roster (D - cut) b roots,
      mixedJetSpan t (τ a) (forms a) (formDegree (D - cut) b roots a) a.1 (order a) ≤
        polynomialJetSpace (ambientTracePolynomial top cut e P) A₀ (jetDegree a))
    (τ_nonzero : ∀ a ∈ roster (D - cut) b roots, ∀ j, τ a j ≠ 0)
    (directions : ∀ a ∈ roster (D - cut) b roots, ∀ j,
      transverseDirection (rootVector (t j)) (forms a j) ≠ 0) :
    (∑ n ∈ range (D - cut + 1),
      (n + 1) * binaryHilbert (binaryInverseForm top cut (evaluatedVector e P A₀)) n) +
      mixedTailRank (D - cut - b) roots ≤
        Module.finrank K (ambientTracePolynomial top cut e P).range := by
  let T := ambientTracePolynomial top cut e P
  let k := D - cut
  let F := binaryInverseForm top cut (evaluatedVector e P A₀)
  let _ : Module.Finite K (H Vars K k) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg Vars K k)
  have byDegree (n : ℕ) (hn : n ∈ range (k + 1)) :
      (n + 1) * binaryHilbert F n + ∑ a ∈ rosterAt k b roots n, weight k b roots a ≤
        Module.finrank K (polynomialJetSpace T A₀ n) := by
    have within : n ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hn)
    let pure := actualPureJetSpan top cut e P A₀ within
    let pool := polynomialJetSpace T A₀ n
    let _ : Module.Finite K pool := Module.Finite.map _ _
    have inPool : pure ≤ pool :=
      actualPureJetSpan_le_polynomialJetSpace top cut e P openPoly A₀ baseOnOpen kills within
    have killed : ∀ r, 0 < r → pure ≤ LinearMap.ker (determinantDifferential ^ r) :=
      fun _ r_pos => actualPureJetSpan_le_ker_pow top cut e P openPoly A₀ baseOnOpen kills within r_pos
    have mixedIn' (a) (ha : a ∈ rosterAt k b roots n) :
        mixedJetSpan t (τ a) (forms a) (formDegree k b roots a) a.1 (order a) ≤ pool := by
      have included := mixedIn a (mem_filter.mp ha).1
      rw [(mem_filter.mp ha).2] at included
      exact included
    have newRank := mixedStrata_at_degree_rank positive t τ forms distinct pure pool inPool killed mixedIn'
      (fun a ha => τ_nonzero a (mem_filter.mp ha).1) (fun a ha => directions a (mem_filter.mp ha).1)
    have pureRank : (n + 1) * binaryHilbert F n ≤ Module.finrank K pure :=
      pure_polynomial_span_rank top cut e P openPoly A₀ baseOnOpen kills within
    exact (Nat.add_le_add_right pureRank _).trans newRank
  have charged := sum_le_sum byDegree
  rw [sum_add_distrib, roster_weight_sum_eq_S1 positive root_bound] at charged
  have allLayers : (∑ n ∈ range (k + 1), Module.finrank K (polynomialJetSpace T A₀ n)) ≤
      Module.finrank K T.range := by
    simpa only [polynomialJet_dimension] using bound_jet_sum T A₀ (k + 1)
  exact charged.trans allLayers

end Rank

end

end KiwiLean.R402.MixedStrataStack
