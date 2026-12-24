import KiwiLean.R552.DeletionFlags
import Mathlib.Basic.Real.Basic

/-! # Exact weighted deletion identity (PROOF.md §1)

The graph comparison is a reindexing of an arbitrary weight associated
with a large matching and a free vertex. The subsequent inequalities
will use only this identity, free-degree changes, and symmetry of the
oriented free edges.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V R : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def coveredNeighborEquiv (M : Finset (Sym2 V)) (u : V) :
    CoveredNeighbor G M u ≃ (↑((covered M).filter (G.Adj u)) : Type _) :=
  Equiv.subtypeEquivRight (fun _ => Finset.mem_filter.symm)

/-- Each chosen free vertex contributes one copy of its weight for
every covered neighbor. -/
theorem sum_deletion [AddCommMonoid R] (t : ℕ) (weight : Finset (Sym2 V) → V → R) :
    (∑ M : SizedMatching G (t+1), ∑ u ∈ free M.1,
      ((covered M.1).filter (G.Adj u)).card • weight M.1 u) =
      ∑ M : SizedMatching G t, ∑ u ∈ free M.1,
        ∑ v ∈ freeNeighbors G M.1 u, ∑ w ∈ (freeNeighbors G M.1 v).erase u,
          weight (insert s(v,w) M.1) u := by
  classical
  calc
    _ = ∑ p : (Σ M : SizedMatching G (t+1),
        Σ u : (↑(free M.1) : Type _), CoveredNeighbor G M.1 u), weight p.1.1 p.2.1 := by
      simp only [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Finset.sum_coe_sort]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_const,Finset.card_univ]
      exact congrArg (· • weight M.1 u)
        ((Fintype.card_congr (coveredNeighborEquiv G M.1 u)).trans (Fintype.card_coe _)).symm
    _ = ∑ p : (Σ M : SizedMatching G t,
        Σ u : (↑(free M.1) : Type _), Σ v : (↑(freeNeighbors G M.1 u) : Type _),
          (↑((freeNeighbors G M.1 v).erase u) : Type _)),
          weight (insert s(p.2.2.1.1,p.2.2.2.1) p.1.1) p.2.1 :=
      Fintype.sum_equiv (deletionIndicesEquiv G t) _ _ (deletionIndicesEquiv_weight G weight)
    _ = _ := by
      simp only [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [← Finset.sum_coe_sort (free M.1)]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_coe_sort (freeNeighbors G M.1 u)]
      refine Finset.sum_congr rfl fun v _ => ?_
      exact Finset.sum_coe_sort ((freeNeighbors G M.1 v).erase u)
        (fun w : V => weight (insert s(v.1,w) M.1) u.1)

/-- The deletion statistic `A_t(F)` in the manuscript. -/
def deletionStatistic (t : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ M : SizedMatching G t, ∑ u ∈ free M.1, F (freeDegree G M.1 u)

/-- Exact reindexing before applying any monotonicity to the local test. -/
theorem deletionStatistic_expand {d t : ℕ} (hr : G.IsRegularOfDegree d) (h : ℕ → ℝ) :
    deletionStatistic G (t+1) (fun r => ((d:ℝ) - r) * h r) =
      ∑ M : SizedMatching G t, ∑ u ∈ free M.1,
        ∑ v ∈ freeNeighbors G M.1 u, ∑ w ∈ (freeNeighbors G M.1 v).erase u,
          h (freeDegree G (insert s(v,w) M.1) u) := by
  rw [deletionStatistic,← sum_deletion G t (fun M u => h (freeDegree G M u))]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u _ => ?_
  have hi := freeNeighbors_card_add_covered G M.1 u
  rw [hr.degree_eq] at hi
  have he : (d:ℝ) - freeDegree G M.1 u = ((covered M.1).filter (G.Adj u)).card := by
    exact sub_eq_of_eq_add (by exact_mod_cast (hi.symm.trans (Nat.add_comm _ _)))
  rw [he,nsmul_eq_mul]

theorem deletionStatistic_const (t : ℕ) (c : ℝ) :
    deletionStatistic G t (fun _ => c) =
      (matchingCount G t : ℝ) * (Fintype.card V - 2*t : ℕ) * c := by
  rw [deletionStatistic]
  have he (M : SizedMatching G t) : (free M.1).card = Fintype.card V - 2*t := by
    have hc := free_card_add M.2.1
    rw [M.2.2] at hc
    omega
  simp only [Finset.sum_const,he,nsmul_eq_mul,Finset.card_univ,matchingCount_eq_card,
    mul_assoc]

end KiwiLean.R552
