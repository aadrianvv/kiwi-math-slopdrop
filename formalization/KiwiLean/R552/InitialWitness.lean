import KiwiLean.R552.InitialDeletion

/-! # A strict correction at level zero or one, uniformly in the test -/

set_option autoImplicit false
noncomputable section
open Set Finset SimpleGraph
namespace KiwiLean.R552.Initial

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def Witness (d t : ℕ) : Prop :=
  ∀ h : ℕ → ℝ, Antitone h → (∀ i < d-1, h (i+1) < h i) → 0 < loss G t h

lemma loss_pos {t : ℕ} (M : SizedMatching G t) {h : ℕ → ℝ} (hh : Antitone h)
    (hp : 0 < graphSlack G M.1 h) : 0 < loss G t h :=
  hp.trans_le (Finset.single_le_sum (f := fun J : SizedMatching G t => graphSlack G J.1 h)
    (fun _ _ => graphSlack_nonneg G hh) (Finset.mem_univ M))

theorem early_witness {q d : ℕ} (hd : 0 < d) (hn : Fintype.card V = 2*q*d)
    (hr : G.IsRegularOfDegree d) (hg : ¬ IsBlockUnion G q d) :
    ∃ t ≤ 1, Witness G d t := by
  by_cases ht : KiwiLean.R549.TriangleWitness G
  · obtain ⟨u,v,w,huv,huw,hvw⟩ := ht
    let M : SizedMatching G 0 := ⟨∅,isMatching_empty,Finset.card_empty⟩
    have hu : u ∈ free M.1 := by simp [M,free]
    have hv : v ∈ freeNeighbors G M.1 u := (mem_freeNeighbors G).mpr ⟨by simp [M,free],huv⟩
    have hw : w ∈ (freeNeighbors G M.1 v).erase u := Finset.mem_erase.mpr
      ⟨huw.ne.symm,(mem_freeNeighbors G).mpr ⟨by simp [M,free],hvw⟩⟩
    refine ⟨0,by decide,fun h hh hs => ?_⟩
    exact loss_pos G M hh (graphSlack_pos_of_triangle G hr hh hs hu hv hw huw)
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
    refine ⟨1,by decide,fun h hh hs => ?_⟩
    exact loss_pos G M hh (graphSlack_pos_of_degree_lt G hr hh hs hu
      ((mem_freeNeighbors G).mpr ⟨hwfree,hvw⟩) hlt)

#print axioms early_witness
end KiwiLean.R552.Initial
