import KiwiLean.R404.TriangularRecenteredReservoirMass
import KiwiLean.R404.TriangularCanonicalShieldBudget
import KiwiLean.R404.TriangularActualGoodRecordRow

/-! A literal selected exterior record yields an ordinary §9 row.
Only per-candidate upper-tail and Fourier bounds are supplied: the
marginals, their reindexing and fourth moment score are actual. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory ProbabilityTheory Finset Complex
open scoped ENNReal Classical Topology BigOperators ProbabilityTheory

namespace KiwiLean.R404.Triangular
namespace AnnularCandidate
variable {l : ℕ} (C : AnnularCandidate 0 l)

theorem integrable_fixedInteriorCount_fourth (seed : Site) (p : Set.Icc (0:ℝ) 1)
    {L : ℝ} (hL : 0 < L) :
    Integrable (fun ω => ((C.fixedInteriorCount seed ω:ℝ)/L)^4) (siteLaw p) := by
  let f (n : ℕ) := ((n:ℝ)/L)^4
  have hM : Measurable (fun ω => f (C.fixedInteriorCount seed ω)) :=
    (measurable_of_countable f).comp (C.measurable_fixedInteriorCount seed)
  refine (integrable_const (((C.inside.ncard:ℝ)/L)^4)).mono' hM.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have H : C.fixedInteriorCount seed ω ≤ C.inside.ncard :=
    Set.ncard_le_ncard inter_subset_left C.finite_inside
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (by exact_mod_cast H) hL.le) 4

end AnnularCandidate

def canonicalShieldOrdinaryRow (p : Set.Icc (0:ℝ) 1) {k l : ℕ}
    (hl : 0 < l) (hConfine : ShieldConfinement (k+1) l)
    (q : CanonicalShieldCode (Nat.succ_pos k) hl hConfine) (n : ℕ)
    (hpos : siteLaw p ((canonicalShieldPartition p (Nat.succ_pos k) hl hConfine).record q) ≠ 0)
    {A B a D : ℝ} {δ : ℝ≥0∞}
    (hD : 1 ≤ D) (ha : 0 < a)
    (hπ : 1 ≤ Real.pi*(l:ℝ)^volumeExponent)
    (hScore : (canonicalShieldPartition p (Nat.succ_pos k) hl hConfine).recordMomentScore
      ((l:ℝ)^volumeExponent) q ≤ B*((k:ℝ)+1))
    (hStart : ∀ W : ℕ, (W:ℝ) ≤ B*((k:ℝ)+1)*(l:ℝ)^volumeExponent →
      W ≤ n ∧ (W:ℝ)+(l:ℝ)^volumeExponent*(((k:ℝ)+1)+B*((k:ℝ)+1)) ≤ (n:ℝ))
    (hEnd : (n:ℝ) ≤ 2*(A*(l:ℝ)^volumeExponent)*(k:ℝ))
    (tail : ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
      δ ≤ siteLaw p {ω | 4*A*(l:ℝ)^volumeExponent ≤ (C.recenter.fixedInteriorCount seed ω:ℝ)})
    (freq : ∀ {center : Site} (C : AnnularCandidate center l) {seed : Site}, seed ∈ C.recenter.boundary →
      ∀ u, |u| ≤ Real.pi*(l:ℝ)^volumeExponent →
        ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
          1-a*min (u^2) 1 ∧
        ‖∫ ω, latticePhase (u/(l:ℝ)^volumeExponent) (C.recenter.fixedInteriorCount seed ω) ∂siteLaw p‖ ≤
          recordDecay a D u) :
    ReservoirRecordRow k A B a (min a 1) δ (recordDecay a D) := by
  let Q := canonicalShieldPartition p (Nat.succ_pos k) hl hConfine
  let e := canonicalShieldIndex p q
  let C (j : Fin (k+1)) := q.val.1 j
  let seed (j : Fin (k+1)) := (C j).recenter.val.vertex 0
  let L : ℝ := (l:ℝ)^volumeExponent
  have hL : 0 < L := Real.rpow_pos_of_pos (by exact_mod_cast hl) _
  have hs (j : Fin (k+1)) : seed j ∈ (C j).recenter.boundary := ⟨0,rfl⟩
  have hLaw (j : Fin (k+1)) : Q.marginal q (e j) =
      Measure.map ((C j).recenter.fixedInteriorCount (seed j)) (siteLaw p) :=
    (canonicalShieldPartition_conditional_wiredMassLaw p q hpos j).trans
      ((C j).recentered_wiredMassLaw_eq_fixedInterior (q.val.1.layout hl) j rfl rfl (hs j) p)
  refine Q.ordinaryRowOfScore q hpos e hD ha hL hπ n hScore hStart hEnd ?_ ?_ ?_
  · intro j _hj
    rw [hLaw j,Measure.map_apply ((C j).recenter.measurable_fixedInteriorCount (seed j))
      ((to_countable _).measurableSet)]
    exact tail (C j) (hs j)
  · intro j
    rw [hLaw j]
    exact (integrable_map_measure (measurable_of_countable (fun n : ℕ => ((n:ℝ)/L)^4)).aestronglyMeasurable
      ((C j).recenter.measurable_fixedInteriorCount (seed j)).aemeasurable).mpr
      ((C j).recenter.integrable_fixedInteriorCount_fourth (seed j) p hL)
  · intro j u hu
    rw [hLaw j,integral_map ((C j).recenter.measurable_fixedInteriorCount (seed j)).aemeasurable
      (measurable_of_countable (latticePhase (u/L))).aestronglyMeasurable]
    exact freq (C j) (hs j) u hu

#print axioms canonicalShieldOrdinaryRow
end KiwiLean.R404.Triangular
