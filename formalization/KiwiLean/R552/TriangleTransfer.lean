import KiwiLean.R552.Codegrees
import KiwiLean.R552.SwitchMean
import KiwiLean.R552.FreeProbability

/-!
# Ordered triangles under the free-vertex law

Marking an ordered triangle gives precisely one joint vacancy event
on its three vertices. The conditional probabilities need not factor.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]

lemma common_inner (u v : V) :
    common G u v = ∑ z ∈ G.neighborFinset v, if G.Adj u z then 1 else 0 := by
  rw [common,sum_boole]
  congr 2
  ext z
  simp [and_comm]

lemma triangle_expansion (M : Finset (Sym2 V)) :
    orderedFreeTriangles G M = ∑ u, ∑ v ∈ G.neighborFinset u,
       ∑ z ∈ G.neighborFinset v, if G.Adj u z then freeTest {u,v,z} M else 0 := by
  have he (u : V) : (G.neighborFinset u).filter (· ∈ free M) = freeNeighbors G M u := by
    ext v
    simp [and_comm]
  unfold orderedFreeTriangles
  symm
  rw [← sum_subset (subset_univ (free M))]
  · refine sum_congr rfl fun u hu => ?_
    have hs (u : V) : freeNeighbors G M u ⊆ G.neighborFinset u := by
      rw [← he]
      exact filter_subset _ _
    rw [← sum_subset (hs u)]
    · refine sum_congr rfl fun v hv => ?_
      have hv' := ((mem_freeNeighbors G).mp hv).1
      rw [← sum_subset ((erase_subset u (freeNeighbors G M v)).trans (hs v))]
      · refine sum_congr rfl fun z hz => ?_
        have hz' := ((mem_freeNeighbors G).mp (mem_of_mem_erase hz)).1
        simp only [freeTest,insert_subset_iff,singleton_subset_iff,hu,hv',hz',true_and,ite_true]
      · intro z hz hn
        by_cases h : G.Adj u z
        · have hz' : z ∉ free M := fun hz' => hn (mem_erase.mpr ⟨h.ne.symm,
            (mem_freeNeighbors G).mpr ⟨hz',(G.mem_neighborFinset v z).mp hz⟩⟩)
          simp [freeTest,insert_subset_iff,hz']
        · simp [h]
    · intro v hv hn
      have hv' : v ∉ free M := fun hv' => hn ((mem_freeNeighbors G).mpr
          ⟨hv',(G.mem_neighborFinset u v).mp hv⟩)
      simp [freeTest,insert_subset_iff,hv']
  · intro u _ hu
    simp [freeTest,insert_subset_iff,hu]

lemma orderedTriangles_empty : orderedFreeTriangles G ∅ = triangles G := by
  rw [triangle_expansion,triangles]
  simp only [common_inner]
  simp [freeTest,free]

theorem triangle_transfer {x p : ℝ}
    (hp : ∀ A : Finset V, A.card ≤ 3 → p ≤ freeProbability G x A) :
    p * triangles G ≤ gibbsMean G x (orderedFreeTriangles G) := by
  have h := funext (triangle_expansion G)
  rw [h,triangles]
  simp only [common_inner,mul_sum]
  simp_rw [mean_sum]
  refine sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun z _ => ?_
  by_cases hu : G.Adj u z
  · simp only [hu,ite_true,mul_one]
    apply hp
    have h1 := card_insert_le u ({v,z} : Finset V)
    have h2 := card_insert_le v ({z} : Finset V)
    rw [card_singleton] at h2
    omega
  · simp [hu,gibbsMean]

#print axioms orderedTriangles_empty
#print axioms triangle_transfer
end KiwiLean.R552.Switch
