import KiwiLean.R411.IntervalDilation

/-! # The pointwise supremum in the original coordinates

The global endpoint conclusion follows from the small-neighborhood
estimate at a single normalized length. No attainment of any supremum
over the function class is assumed.
-/
noncomputable section
namespace KiwiLean.R411
open Set Spline

variable {n k : ℕ} {s τ x e : ℝ} {F : ℝ → ℝ}

theorem endpoint_transfer (hk : k < n) (hs : 1 ≤ s) (he : s^n*sigma n = τ)
    (hd : EndpointDominates n k (2*s)) (hf : JetClass n τ (-1) 1 F) (hep : |e| = 1) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      ∀ x ∈ Icc (-1:ℝ) 1, |iteratedDeriv k F x| ≤ |iteratedDeriv k G e| := by
  have hn : 0 < n := by omega
  have hp : 0 < s := by linarith
  obtain ⟨G,hg,hbound⟩ := hd _ (hf.normalized hn hp he)
  have hv : |-s*e| = s := by rw [abs_mul,abs_neg,abs_of_pos hp,hep,mul_one]
  refine ⟨rescale s (-s*e) G,hg.denormalized hn hp he hv,?_⟩
  intro x hx
  have ht : s*(x+1) ∈ Icc 0 (2*s) := by
    rw [mul_comm s]
    exact ⟨mul_nonneg (by linarith [hx.1]) hp.le,
      mul_le_mul_of_nonneg_right (by linarith [hx.2]) hp.le⟩
  have hh := hbound _ ht
  rw [rescale_jet hf.1 hk,inv_mul_cancel_left₀ hp.ne',show -1+(x+1) = x by ring,
    abs_mul,abs_pow,abs_of_pos (inv_pos.mpr hp),inv_pow,inv_mul_le_iff₀ (by positivity)] at hh
  have hz : s+-s*e*e = 0 := by rw [mul_assoc,←sq,←sq_abs,hep]; ring
  rwa [rescale_jet hg.1 hk,hz,abs_mul,abs_pow,hv]

def jetValues (n k : ℕ) (τ x : ℝ) :=
  {v : ℝ | ∃ F : ℝ → ℝ, JetClass n τ (-1) 1 F ∧ |iteratedDeriv k F x| = v}

def pointSup (n k : ℕ) (τ x : ℝ) := sSup (jetValues n k τ x)

theorem jetValues_nonempty (hτ : 0 ≤ τ) (n k : ℕ) (x : ℝ) :
    (jetValues n k τ x).Nonempty := by
  refine ⟨_,(fun _ => 0),?_,rfl⟩
  refine ⟨contDiff_const,fun _ _ => by norm_num,?_⟩
  intro a _ b _
  have hz : iteratedDeriv (n-1) (fun _ : ℝ => (0:ℝ)) = 0 := by funext t; simp
  rw [hz,Pi.zero_apply,Pi.zero_apply,sub_zero,abs_zero]
  exact mul_nonneg hτ (abs_nonneg _)

theorem jetValues_bounded (hk : k < n) (hs : 1 ≤ s) (he : s^n*sigma n = τ)
    (hd : EndpointDominates n k (2*s)) (hx : x ∈ Icc (-1:ℝ) 1) :
    BddAbove (jetValues n k τ x) := by
  refine ⟨s^k*D n k,?_⟩
  rintro _ ⟨F,hf,rfl⟩
  obtain ⟨G,hg,hbound⟩ := endpoint_transfer hk hs he hd hf (show |(-1:ℝ)| = 1 by norm_num)
  exact (hbound x hx).trans (hg.left_bound hk hs he)

theorem pointSup_le_endpoint (hk : k < n) (hs : 1 ≤ s) (he : s^n*sigma n = τ)
    (hd : EndpointDominates n k (2*s)) (hx : x ∈ Icc (-1:ℝ) 1) (hep : |e| = 1) :
    pointSup n k τ x ≤ pointSup n k τ e := by
  have hτ : 0 ≤ τ := by
    rw [←he]
    unfold sigma
    have hp : 0 < s := by linarith
    positivity
  apply csSup_le (jetValues_nonempty hτ _ _ _)
  rintro _ ⟨F,hf,rfl⟩
  obtain ⟨G,hg,hbound⟩ := endpoint_transfer hk hs he hd hf hep
  exact (hbound x hx).trans (le_csSup
    (jetValues_bounded hk hs he hd (abs_le.mp hep.le)) ⟨G,hg,rfl⟩)

def Karlin (n k : ℕ) (τ : ℝ) :=
  IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
    pointSup n k τ 1 = pointSup n k τ (-1)

theorem karlin_of_dominates (hk : k < n) (hs : 1 ≤ s) (he : s^n*sigma n = τ)
    (hd : EndpointDominates n k (2*s)) : Karlin n k τ := by
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  refine ⟨⟨⟨1,hp,rfl⟩,?_⟩,le_antisymm (pointSup_le_endpoint hk hs he hd hp (by norm_num))
    (pointSup_le_endpoint hk hs he hd hm (by norm_num))⟩
  rintro _ ⟨x,hx,rfl⟩
  exact pointSup_le_endpoint hk hs he hd hx abs_one

theorem karlin_of_small (hk : 38 ≤ k) (hr : 26 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : sigma n ≤ τ)
    (small : ∀ L : ℝ, 2 ≤ L → SmallNeighborhood n k L) : Karlin n k τ := by
  obtain ⟨s,hs,he⟩ := stretch_exists (by omega) hτ
  have hL : 2 ≤ 2*s := by linarith
  exact karlin_of_dominates (by omega) hs he
    (endpoint_of_small hk hr range hL (small _ hL))

#print axioms karlin_of_small
end KiwiLean.R411
