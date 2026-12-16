import KiwiLean.R552.OccupancySlack
import KiwiLean.R552.GraphSlackStrict
import KiwiLean.R552.Witnesses

/-! # A strict logarithmic discrepancy off the block union

A triangle contributes a strict wedge correction at the empty
matching. Otherwise, a non-block component supplies an induced
four-vertex path and a one-edge matching with unequal free degrees.
The Gibbs weight of each witness is strictly positive.
-/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem gibbsMean_pos {x : ℝ} (hx : 0 < x) {f : Finset (Sym2 V) → ℝ}
    (hf : ∀ M : Matching G, 0 ≤ f M.1) {t : ℕ} (M : SizedMatching G t) (hM : 0 < f M.1) :
    0 < gibbsMean G x f := by
  have ht : t ∈ range (matchLimit V+1) := by
    have H := free_card_add M.2.1
    rw [M.2.2] at H
    simp only [Finset.mem_range,matchLimit]
    omega
  rw [gibbsMean]
  refine div_pos ?_ (matchValue_pos G hx.le)
  have he : f M.1 ≤ ∑ J : SizedMatching G t, f J.1 :=
    Finset.single_le_sum (fun J _ => hf ⟨J.1,J.2.1⟩) (Finset.mem_univ M)
  exact (mul_pos (pow_pos hx t) (hM.trans_le he)).trans_le
    (Finset.single_le_sum (f := fun n => x^n * ∑ J : SizedMatching G n, f J.1)
      (fun n _ => mul_nonneg (pow_nonneg hx.le n) (Finset.sum_nonneg
      fun (J : SizedMatching G n) _ => hf ⟨J.1,J.2.1⟩)) ht)

/-- Every non-reference regular graph has a positive-slack matching. -/
theorem exists_positive_slack {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) {h : ℕ → ℝ} (hh : Antitone h)
    (hs : ∀ i < d-1, h (i+1) < h i) :
    ∃ (t : ℕ) (M : SizedMatching G t), 0 < graphSlack G M.1 h := by
  by_cases ht : KiwiLean.R549.TriangleWitness G
  · obtain ⟨u,v,w,huv,huw,hvw⟩ := ht
    let M : SizedMatching G 0 := ⟨∅,isMatching_empty,Finset.card_empty⟩
    have hu : u ∈ free M.1 := by simp [M,free]
    have hv : v ∈ freeNeighbors G M.1 u := (mem_freeNeighbors G).mpr ⟨by simp [M,free],huv⟩
    have hw : w ∈ (freeNeighbors G M.1 v).erase u := Finset.mem_erase.mpr
      ⟨huw.ne.symm,(mem_freeNeighbors G).mpr ⟨by simp [M,free],hvw⟩⟩
    exact ⟨0,M,graphSlack_pos_of_triangle G hr hh hs hu hv hw huw⟩
  · have H : ¬ KiwiLean.R549.BalancedBipartiteBlocks G d := fun h =>
      hg (isBlockUnion_of_balancedBlocks hd hn h)
    have hP : PathWitness G := by
      by_contra hp
      exact H ((balancedBlocks_iff_noPaths hd hr).mpr ⟨ht,hp⟩)
    obtain ⟨b,a,v,w,p⟩ := hP
    obtain ⟨hM,he,hv,hw⟩ := inducedP4_freeDegrees hr p
    let M : SizedMatching G 1 := ⟨{s(b,a)},hM,Finset.card_singleton _⟩
    obtain ⟨hvw,hu,hwfree⟩ := insertable_mk.mp he
    have hlt : freeDegree G M.1 v < freeDegree G M.1 w := by
      dsimp only [M]
      omega
    exact ⟨1,M,graphSlack_pos_of_degree_lt G hr hh hs hu
      ((mem_freeNeighbors G).mpr ⟨hwfree,hvw⟩) hlt⟩

theorem logDiscrepancy_deriv_pos {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) {x : ℝ} (hx : 0 < x) :
    0 < deriv (logDiscrepancy G q d) x := by
  obtain ⟨D,rfl⟩ : ∃ D : ℕ, d = D+1 := ⟨d-1,by omega⟩
  obtain ⟨h,hh,hp,hs,he⟩ := exists_discrepancy_derivative_slack G hn hr hx
  obtain ⟨t,M,hM⟩ := exists_positive_slack G hd hn hr hg hh (by simpa using hs)
  have hm := gibbsMean_pos G hx (f := fun J => graphSlack G J h)
    (fun J => graphSlack_nonneg G (M := J.1) hh) M hM
  apply pos_of_mul_pos_left _ hx.le
  rw [mul_comm,he]
  have h₀ := hp 0 (Nat.zero_le _)
  positivity

theorem logDiscrepancy_strictMono {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) :
    StrictMonoOn (logDiscrepancy G q d) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · intro x hx
    exact (logDiscrepancy_hasDerivAt G q d (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact logDiscrepancy_deriv_pos G hd hn hr hg (Set.mem_Ioi.mp hx)

theorem logDiscrepancy_pos {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) {x : ℝ} (hx : 0 < x) :
    0 < logDiscrepancy G q d x := by
  have he := logDiscrepancy_strictMono G hd hn hr hg
    (Set.mem_Ici.mpr (le_rfl : (0:ℝ) ≤ 0)) (Set.mem_Ici.mpr hx.le) hx
  simpa [logDiscrepancy,matchValue_zero] using he

#print axioms logDiscrepancy_deriv_pos

end KiwiLean.R552
