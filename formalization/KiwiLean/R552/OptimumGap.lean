import KiwiLean.R552.FixedDefectGap
import KiwiLean.R552.MinimumEdits

/-!
# Fixed-defect transfer on arbitrary vertex types

The only stability premise in this intermediate implication is the
small common-neighbor and triangle statistic. An actual minimizing
relabeling is used; its choice does not change any matching count.
-/

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace KiwiLean.R552
open Rounding Switch

lemma logDiscrepancy_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (q d : ℕ) (x : ℝ) :
    logDiscrepancy G q d x = logDiscrepancy H q d x := by
  rw [logDiscrepancy,logDiscrepancy,← Profile.value_matching G,← Profile.value_matching H,
    matchingPolynomial_iso e]

theorem fixed_defect_gap_of_ratio {W : ℕ → Type*} [∀ n, DecidableEq (W n)] [∀ n, Fintype (W n)]
    {q s : ℕ} [NeZero q] {d : ℕ → ℕ} (H : ∀ n, SimpleGraph (W n))
    [∀ n, DecidableRel (H n).Adj]
    (hd : Tendsto d atTop atTop)
    (hreg : ∀ᶠ n in atTop, (H n).IsRegularOfDegree (d n))
    (hord : ∀ n, Fintype.card (W n) = 2*q*d n)
    (hw : Tendsto (fun n => errorRatio (H n) (d n)) atTop (𝓝 0))
    (hv : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (H n) (q*d n-s)) :
    Tendsto (fun n => logDiscrepancy (H n) q (d n) (q*(d n : ℝ))) atTop (𝓝 0) := by
  classical
  let e (n : ℕ) := optimum (H n) (hord n)
  let G (n : ℕ) := (H n).comap (e n)
  let he (n : ℕ) : G n ≃g H n := SimpleGraph.Iso.comap (e n) (H n)
  have h1 : ∀ᶠ n in atTop, (G n).IsRegularOfDegree (d n) := by
    filter_upwards [hreg] with n hn
    exact regular_reindex (H n) hn (e n)
  have h2 : ∀ᶠ n in atTop, matchingCount (blockGraph q (d n)) (q*d n-s) ≤
      matchingCount (G n) (q*d n-s) := by
    filter_upwards [hv] with n hn
    rwa [matchingCount_iso (he n)]
  have hedit := subquadratic_edits (b := fun _ => q) H hord hd hreg hw
  exact (fixed_defect_gap G hd h1 hedit h2).congr'
    (Eventually.of_forall fun n => logDiscrepancy_iso (he n) _ _ _)

#print axioms fixed_defect_gap_of_ratio
end KiwiLean.R552
