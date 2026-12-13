import KiwiLean.P5e.ConeMeshGap
import KiwiLean.P5d.MeshRecovery
import KiwiLean.P5d.GridWord

/-! Rounding a finite cone chain to distinct mesh cells. The key input
for strictness of the cell labels is pointedness, not a chosen coordinate. -/
namespace KiwiLean.P5e.KOrder
open KiwiLean.P5d KiwiLean.P5e.Squash Finset
noncomputable section

variable {d : ℕ} {K : Set (VectorD d)} {v : VectorD d}

theorem Buffer.ne {x y : VectorD d} {g : ℝ} (h : Buffer K v g x y)
    (hk : Pointed K) (hv : v ∈ K) (hn : v ≠ 0) (hg : 0 < g) : x ≠ y := by
  rintro rfl
  unfold Buffer at h
  rw [sub_self,zero_sub] at h
  exact smul_ne_zero hg.ne' hn (hk.pointed _ (hk.smul g hg.le v hv) (interior_subset h))

theorem rounded_buffer {m R : ℕ} {a : ℝ} (hk : Pointed K)
    (hv : AdmitsUnit K v) (hn : v ≠ 0) (ha : 0 < a) {w : WalkPath d}
    (hb : w ∉ badMesh m (6*a)) (u : ℕ → ↥unitInterval)
    (hu : ∀ i j, i < j → j < R → u i ≤ u j ∧ Buffer K v (26*a) (w (u i)) (w (u j))) :
    meshSample m w ∈ gridGap K v m R (14*a) := by
  choose b hh hc using fun i ↦ point_cell (Nat.succ_pos m) (u i)
  let y := extendWord (meshSample m w)
  have hv' : v ∈ K := hv (Metric.mem_closedBall_self zero_le_one)
  have he (i : ℕ) : ‖y (b i) - w (u i)‖ ≤ 6*a := by
    have hd := starts_near hb (hh i) (hc i)
    rwa [dist_eq_norm,starts_eq_mesh m w (hh i)] at hd
  have hg {i j : ℕ} (hij : i < j) (hj : j < R) : Buffer K v (14*a) (y (b i)) (y (b j)) := by
    refine (hu i j hij hj).2.perturb hk hv ?_
    exact (norm_sub_le _ _).trans (by linarith only [he i,he j])
  have ho {i j : ℕ} (hij : i < j) (hj : j < R) : b i < b j := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · exact (hg hij hj).ne hk hv' hn (by positivity) (congrArg y h.symm)
    · have h' := le_antisymm (hu i j hij hj).1 (cell_order (Nat.succ_pos m) (hc j) (hc i) h)
      exact (hu i j hij hj).2.ne hk hv' hn (by positivity) (congrArg (fun t ↦ w t) h')
  have hi : Set.InjOn b (↑(range R) : Set ℕ) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with g|g|g
    · exact ((ho g (mem_range.mp hj)).ne h).elim
    · exact g
    · exact ((ho g (mem_range.mp hi)).ne h.symm).elim
  have hs : (range R).image b ⊆ range (m+1) := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hh j)
  change R ≤ chainLength (Buffer K v (14*a)) (m+1) y
  refine le_trans (le_of_eq ((card_range R).symm.trans (card_image_of_injOn hi).symm))
    (le_optimum (P := Chain (Buffer K v (14*a)) y) hs ?_)
  intro p hp q hq hpq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  have hij : i < j := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · rw [h] at hpq
      exact lt_irrefl _ hpq
    · exact hpq.not_ge (ho h (mem_range.mp hi)).le
  exact hg hij (mem_range.mp hj)

#print axioms rounded_buffer
end
end KiwiLean.P5e.KOrder