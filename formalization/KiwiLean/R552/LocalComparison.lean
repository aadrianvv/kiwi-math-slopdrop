import KiwiLean.R552.WeightedDeletion
import Mathlib.Tactic.Linarith

/-! # The finite local deletion inequality

Every oriented free edge contributes to its two orientations. The
first correction is monotonicity on the added wedge; the second is
the nonnegative product of a difference of degrees and the reversed
difference of test values.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev OrientedFree (M : Finset (Sym2 V)) :=
  Σ u : (↑(free M) : Type _), (↑(freeNeighbors G M u) : Type _)

def reverseFree (M : Finset (Sym2 V)) : OrientedFree G M ≃ OrientedFree G M where
  toFun p :=
    let h := (mem_freeNeighbors G).mp p.2.2
    ⟨⟨p.2.1,h.1⟩,⟨p.1.1,(mem_freeNeighbors G).mpr ⟨p.1.2,h.2.symm⟩⟩⟩
  invFun p :=
    let h := (mem_freeNeighbors G).mp p.2.2
    ⟨⟨p.2.1,h.1⟩,⟨p.1.1,(mem_freeNeighbors G).mpr ⟨p.1.2,h.2.symm⟩⟩⟩
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

def freeEdgeSum (M : Finset (Sym2 V)) (f : V → V → ℝ) : ℝ :=
  ∑ u ∈ free M, ∑ v ∈ freeNeighbors G M u, f u v

private theorem freeEdgeSum_eq (M : Finset (Sym2 V)) (f : V → V → ℝ) :
    freeEdgeSum G M f = ∑ p : OrientedFree G M, f p.1 p.2 := by
  rw [freeEdgeSum,Fintype.sum_sigma,← Finset.sum_coe_sort (free M)]
  apply Finset.sum_congr rfl
  intro u _
  exact (Finset.sum_coe_sort (freeNeighbors G M u) (f u)).symm

theorem freeEdgeSum_flip (M : Finset (Sym2 V)) (f : V → V → ℝ) :
    freeEdgeSum G M (fun u v => f v u) = freeEdgeSum G M f := by
  simp only [freeEdgeSum_eq]
  exact Fintype.sum_equiv (reverseFree G M) _ _ (fun _ => rfl)

theorem freeEdgeSum_add (M : Finset (Sym2 V)) (f g : V → V → ℝ) :
    freeEdgeSum G M (fun u v => f u v + g u v) =
      freeEdgeSum G M f + freeEdgeSum G M g := by
  simp only [freeEdgeSum_eq, Finset.sum_add_distrib]

private theorem freeEdgeSum_le (M : Finset (Sym2 V)) {f g : V → V → ℝ}
    (h : ∀ u ∈ free M, ∀ v ∈ freeNeighbors G M u, f u v ≤ g u v) :
    freeEdgeSum G M f ≤ freeEdgeSum G M g :=
  Finset.sum_le_sum fun u hu => Finset.sum_le_sum (h u hu)

private theorem localMonotone (h : ℕ → ℝ) (hh : Antitone h) (a b : ℕ) :
    (a:ℝ) * h a + b * h b ≤ b * h a + a * h b := by
  rcases le_total a b with hab | hba
  · have hb : (a:ℝ) ≤ b := by exact_mod_cast hab
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hh hab))]
  · have ha : (b:ℝ) ≤ a := by exact_mod_cast hba
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (hh hba))]

theorem symmetrized_freeDegrees (M : Finset (Sym2 V)) (h : ℕ → ℝ) (hh : Antitone h) :
    (∑ u ∈ free M, (freeDegree G M u : ℝ) * (↑(freeDegree G M u - 1) : ℝ) *
      h (freeDegree G M u - 1)) ≤
      ∑ u ∈ free M, ∑ v ∈ freeNeighbors G M u, (↑(freeDegree G M v - 1) : ℝ) *
        h (freeDegree G M u - 1) := by
  let c (u : V) := freeDegree G M u - 1
  let f (u _ : V) := (c u : ℝ) * h (c u)
  let g (u v : V) := (c v : ℝ) * h (c u)
  have he : freeEdgeSum G M f + freeEdgeSum G M f ≤ freeEdgeSum G M g + freeEdgeSum G M g := by
    have H := freeEdgeSum_le G M
      (f := fun u v => f u v + f v u) (g := fun u v => g u v + g v u)
      (fun u _ v _ => localMonotone h hh (c u) (c v))
    rw [freeEdgeSum_add,freeEdgeSum_add, freeEdgeSum_flip G M f, freeEdgeSum_flip G M g] at H
    exact H
  have HL : (∑ u ∈ free M, (freeDegree G M u : ℝ) * (c u : ℝ) * h (c u)) =
      freeEdgeSum G M f := by
    simp only [freeEdgeSum,f,Finset.sum_const,nsmul_eq_mul,freeDegree,mul_assoc,c]
  rw [← HL] at he
  change _ ≤ freeEdgeSum G M g
  linarith

private theorem freeDegree_after_wedge (M : Finset (Sym2 V)) {u v w : V}
    (hv : v ∈ freeNeighbors G M u)
    (hw : w ∈ (freeNeighbors G M v).erase u) :
    freeDegree G (insert s(v,w) M) u ≤ freeDegree G M u - 1 := by
  have hv := (mem_freeNeighbors G).mp hv
  have hw := (mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)
  have he : Insertable G M s(v,w) := insertable_mk.mpr ⟨hw.2,hv.1,hw.1⟩
  have ht := degree_two_insert G (u := u) he
  have heq : (if G.Adj u v then 1 else 0 : ℕ) = 1 := by simp [hv.2]
  rw [heq] at ht
  omega

/-- The deletion inequality from the initial range, with all graph
terms and weights instantiated as actual finite matching sums. -/
theorem deletionStatistic_antitone {d t : ℕ} (hr : G.IsRegularOfDegree d)
    (h : ℕ → ℝ) (hh : Antitone h) :
    deletionStatistic G t (fun r => (r:ℝ) * (↑(r - 1) : ℝ) * h (r-1)) ≤
      deletionStatistic G (t+1) (fun r => ((d:ℝ) - r) * h r) := by
  rw [deletionStatistic_expand G hr, deletionStatistic]
  refine Finset.sum_le_sum fun M _ => ?_
  calc
    _ ≤ ∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u, (↑(freeDegree G M.1 v - 1) : ℝ) *
        h (freeDegree G M.1 u - 1) := symmetrized_freeDegrees G M.1 h hh
    _ = ∑ u ∈ free M.1, ∑ v ∈ freeNeighbors G M.1 u,
        ∑ _w ∈ (freeNeighbors G M.1 v).erase u, h (freeDegree G M.1 u - 1) := by
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
      have he : u ∈ freeNeighbors G M.1 v :=
        (mem_freeNeighbors G).mpr ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
      rw [Finset.sum_const, nsmul_eq_mul,Finset.card_erase_of_mem he,freeDegree]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
      exact hh (freeDegree_after_wedge G M.1 hv hw)

end KiwiLean.R552
