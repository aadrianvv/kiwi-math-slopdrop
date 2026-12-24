import KiwiLean.R552.FreeBlocks

/-! # Exactness of the local test on the reference blocks -/

set_option autoImplicit false

open Set Finset SimpleGraph
open scoped BigOperators
noncomputable section
namespace KiwiLean.R552

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- For triangle-free graphs with equal free degrees at adjacent
vertices, each step of the deletion reindexing is an identity. -/
theorem deletionStatistic_of_uniformFree {d t : ℕ} (hr : G.IsRegularOfDegree d)
    (ht : ¬ KiwiLean.R549.TriangleWitness G)
    (hb : ∀ M : SizedMatching G t, ∀ {u v}, u ∈ free M.1 → v ∈ freeNeighbors G M.1 u →
      freeDegree G M.1 u = freeDegree G M.1 v) (h : ℕ → ℝ) :
    deletionStatistic G (t+1) (fun r => ((d:ℝ) - r) * h r) =
      deletionStatistic G t (fun r => (r:ℝ) * (↑(r - 1) : ℝ) * h (r-1)) := by
  rw [deletionStatistic_expand G hr, deletionStatistic]
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun u hu => ?_
  have hi {v w : V} (hv : v ∈ freeNeighbors G M.1 u)
      (hw : w ∈ (freeNeighbors G M.1 v).erase u) :
      freeDegree G (insert s(v,w) M.1) u = freeDegree G M.1 u - 1 := by
    obtain ⟨hv,huv⟩ := (mem_freeNeighbors G).mp hv
    obtain ⟨hw,hvw⟩ := (mem_freeNeighbors G).mp (Finset.mem_of_mem_erase hw)
    have hn : ¬ G.Adj u w := fun huw => ht ⟨u,v,w,huv,huw,hvw⟩
    have he := degree_two_insert G (u := u) (insertable_mk.mpr ⟨hvw,hv,hw⟩)
    simp only [show (if G.Adj u v then 1 else 0 : ℕ) = 1 by simp [huv],
      show (if G.Adj u w then 1 else 0 : ℕ) = 0 by simp [hn],Nat.add_zero] at he
    omega
  calc
    _ = ∑ v ∈ freeNeighbors G M.1 u,
          (freeDegree G M.1 u - 1 : ℕ) • h (freeDegree G M.1 u - 1) := by
      refine Finset.sum_congr rfl fun v hv => ?_
      have he : u ∈ freeNeighbors G M.1 v :=
        (mem_freeNeighbors G).mpr ⟨hu,((mem_freeNeighbors G).mp hv).2.symm⟩
      rw [Finset.sum_congr rfl (fun w hw => congrArg h (hi hv hw)),Finset.sum_const,
        Finset.card_erase_of_mem he,← freeDegree,hb M hu hv]
    _ = _ := by
      rw [Finset.sum_const,← freeDegree,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]

theorem deletionStatistic_blockGraph (q d t : ℕ) (h : ℕ → ℝ) :
    deletionStatistic (blockGraph q d) (t+1) (fun r => ((d:ℝ) - r) * h r) =
      deletionStatistic (blockGraph q d) t (fun r => (r:ℝ) * (↑(r - 1) : ℝ) * h (r-1)) :=
  deletionStatistic_of_uniformFree _ (blockGraph_regular q d) (blockGraph_noTriangle q d)
    (fun M _ _ _ hv => freeDegree_eq_on_block_edge M.2.1 ((mem_freeNeighbors _).mp hv).2) h

end KiwiLean.R552
