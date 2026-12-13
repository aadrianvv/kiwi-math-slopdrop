import KiwiLean.P5e.HorizonWitness
import KiwiLean.P5d.MeshRecovery
import KiwiLean.P5d.GapCertificate
import KiwiLean.P5d.GridWord

/-! Round separated anchored observations to left endpoints. A margin
of 26a leaves a strict mesh gap of 14a after two rounding errors of 6a. -/
namespace KiwiLean.P5e.Bonus
open KiwiLean.P5d Finset Real
open scoped NNReal
noncomputable section

theorem rounded_chain {m K : ℕ} {a : ℝ} (ha : 0 < a) {w : WalkPath 2}
    (hb : w ∉ badMesh m (6*a)) (u : ℕ → ↥unitInterval)
    (hu : ∀ i j, i < j → j < K → u i ≤ u j ∧ GapStep (26*a) (w (u i)) (w (u j))) :
    meshSample m w ∈ meshGap m K (14*a) := by
  choose b hh hc using fun i ↦ point_cell (Nat.succ_pos m) (u i)
  let y := extendWord (meshSample m w)
  have he (i : ℕ) (r : Fin 2) : |y (b i) r - w (u i) r| ≤ 6*a := by
    have hd := (dist_le_pi_dist _ _ r).trans (starts_near hb (hh i) (hc i))
    rwa [Real.dist_eq,starts_eq_mesh m w (hh i)] at hd
  have hg {i j : ℕ} (hij : i < j) (hj : j < K) : GapStep (14*a) (y (b i)) (y (b j)) := by
    intro r
    linarith only [(abs_le.mp (he i r)).2,(abs_le.mp (he j r)).1,(hu i j hij hj).2 r]
  have ho {i j : ℕ} (hij : i < j) (hj : j < K) : b i < b j := by
    by_contra! h
    rcases h.eq_or_lt with h|h
    · have h' := hg hij hj 0
      rw [h] at h'
      linarith
    · have hx := (hu i j hij hj).2 0
      rw [le_antisymm (hu i j hij hj).1 (cell_order (Nat.succ_pos m) (hc j) (hc i) h)] at hx
      linarith
  have hi : Set.InjOn b (↑(range K) : Set ℕ) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with g|g|g
    · exact ((ho g (mem_range.mp hj)).ne h).elim
    · exact g
    · exact ((ho g (mem_range.mp hi)).ne h.symm).elim
  have hs : (range K).image b ⊆ range (m+1) := by
    intro i h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (hh j)
  change K ≤ chainLength (GapStep (14*a)) (m+1) y
  refine le_trans (le_of_eq ((card_range K).symm.trans (card_image_of_injOn hi).symm))
    (le_optimum (P := Chain (GapStep (14*a)) y) hs ?_)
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

def meshMargin (N : ℕ) := 4*log N / √N
def meshSteps (N : ℕ) (H : ℝ) := ⌈H / (8*(104*log N+1))⌉₊

theorem RewardWitness.mesh {N n : ℕ} {T H : ℝ} {w : WalkPath 2} {x : ℝ≥0 → VectorD 2}
    (h : RewardWitness x T n) (hN : 1 < N) (ht : T ≤ N)
    (hw : Rescaled x N w) (hb : w ∉ rough N) (hn : H/8 ≤ n) :
    meshSample (N-1) w ∈ meshGap (N-1) (meshSteps N H) (14*meshMargin N) := by
  have hn' : 0 < N := by omega
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  obtain ⟨u,hu⟩ := h.normalize hn' ht hw
  let L := ⌊104*log N⌋₊+1
  have hL : 0 < L := Nat.succ_pos _
  have hL' : 104*log N < (L:ℝ) := by
    rw [show (L:ℝ) = ⌊104*log N⌋₊+(1:ℝ) by simp [L]]
    exact Nat.lt_floor_add_one _
  have ha : 0 < meshMargin N := by unfold meshMargin; positivity
  refine rounded_chain ha ?_ (fun i ↦ u (i*L)) ?_
  · rwa [show 6*meshMargin N = 24*log N / √N by unfold meshMargin; ring]
  · intro i j hij hj
    have hj' : j*L ≤ n := by
      change j < ⌈H / (8*(104*log N+1))⌉₊ at hj
      have hh := Nat.lt_ceil.mp hj
      rw [lt_div_iff₀ (by positivity)] at hh
      have he : (L:ℝ) ≤ 104*log N+1 := by
        unfold L
        rw [Nat.cast_add,Nat.cast_one]
        exact add_le_add (Nat.floor_le (by positivity)) le_rfl
      apply (Nat.cast_le (α := ℝ)).mp
      rw [Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) j),hh,hn]
    have hi : i*L + L ≤ j*L := by
      simpa only [Nat.succ_mul] using Nat.mul_le_mul_right L (show i+1 ≤ j from hij)
    obtain ⟨hle,hg⟩ := hu (i*L) (j*L) (by omega) hj'
    refine ⟨hle,fun r ↦ ?_⟩
    have hdiff : (L:ℝ) ≤ (↑(j*L:ℕ):ℝ) - (↑(i*L:ℕ):ℝ) := by
      rw [le_sub_iff_add_le',← Nat.cast_add]
      exact Nat.cast_le.mpr hi
    have hs : 0 < √N := by positivity
    rw [← lt_sub_iff_add_lt',meshMargin,← mul_div_assoc,div_lt_iff₀ hs]
    linarith only [hL',hdiff,hg r]

#print axioms RewardWitness.mesh
end
end KiwiLean.P5e.Bonus
