import KiwiLean.R412.CollapseLength

/-!
# R412: the elementary length and unit-ball estimates for an arc cover

For the folded target use clamped arclength parameterizations. The
only graph-specific input is that a route from a point on an edge
either follows that edge or exits at one of its endpoints. This
gives three interval windows per edge, even on a short cycle.
-/

set_option autoImplicit false
open MeasureTheory Measure Metric Set
open scoped ENNReal
noncomputable section

namespace KiwiLean.R412.Adaptive

variable {Y E J : Type*} [MetricSpace Y]

structure Host (Y E : Type*) [MetricSpace Y] where
  length : E → ℝ
  atPos : E → ℝ → Y
  lip : ∀ e, LipschitzWith 1 (atPos e)
  cover : ∀ y, ∃ e, ∃ a ∈ Icc 0 (length e), y = atPos e a
  exit : ∀ e, ∀ t ∈ Icc 0 (length e), ∀ f, ∀ a ∈ Icc 0 (length f),
    min (min t (length e-t)) |t-a| ≤ dist (atPos e t) (atPos f a)

structure ArcCover (T : Set Y) (J : Type*) (w : ℝ) where
  arc : J → ℝ → Y
  lip : ∀ i, LipschitzWith 1 (arc i)
  cover : ∀ y ∈ T, ∃ i, ∃ t ∈ Icc 0 w, y = arc i t

variable {T : Set Y} {w R : ℝ}

theorem Host.windows (G : Host Y E) (x : Y) (R : ℝ) :
    Nonempty (ArcCover (ball x R) (E × Fin 3) (2*R)) := by
  obtain ⟨f,a,ha,rfl⟩ := G.cover x
  let c : E × Fin 3 → ℝ := fun i =>
    if i.2 = 0 then 0 else if i.2 = 1 then G.length i.1 else a
  let F (i : E × Fin 3) (t : ℝ) := G.atPos i.1 (t+c i-R)
  refine ⟨⟨F,fun i => lipschitzWith_iff_dist_le_mul.mpr ?_,?_⟩⟩
  · intro s t
    have hh := lipschitzWith_iff_dist_le_mul.mp (G.lip i.1) (s+c i-R) (t+c i-R)
    rwa [Real.dist_eq (s+c i-R),show s+c i-R-(t+c i-R) = s-t by ring,← Real.dist_eq] at hh
  · intro y hy
    obtain ⟨e,t,ht,rfl⟩ := G.cover y
    have he := (G.exit e t ht f a ha).trans_lt (mem_ball.mp hy)
    have hc : ∃ k : Fin 3, |t-c (e,k)| ≤ R := by
      rcases min_lt_iff.mp he with h|h
      · rcases min_lt_iff.mp h with h|h
        · exact ⟨0,by simp [c,abs_of_nonneg ht.1,h.le]⟩
        · exact ⟨1,by simp [c,abs_of_nonpos (sub_nonpos.mpr ht.2)]; linarith⟩
      · exact ⟨2,by simpa [c] using h.le⟩
    obtain ⟨k,hk⟩ := hc
    obtain ⟨hl,hu⟩ := abs_le.mp hk
    refine ⟨(e,k),t-c (e,k)+R,⟨by linarith,by linarith⟩,?_⟩
    unfold F
    rw [show t-c (e,k)+R+c (e,k)-R=t by ring]

namespace ArcCover

variable [Fintype J] (H : ArcCover T J w)

include H in
theorem unit_cover (hw : 0 ≤ w) :
    ∃ B : Finset Y, (B.card:ℝ) ≤ Fintype.card J*(w+1) ∧ ∀ y ∈ T, ∃ x ∈ B, dist y x ≤ 1 := by
  classical
  let f (i : J × Fin (⌊w⌋₊+1)) := H.arc i.1 i.2.val
  refine ⟨Finset.univ.image f,?_,?_⟩
  · have hh := Finset.card_image_le (f := f) (s := Finset.univ)
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] at hh
    exact (show ((Finset.univ.image f).card : ℝ) ≤ Fintype.card J * (⌊w⌋₊+1:ℝ)
      by exact_mod_cast hh).trans (mul_le_mul_of_nonneg_left (by linarith [Nat.floor_le hw]) (by positivity))
  · intro y hy
    obtain ⟨i,t,ht,rfl⟩ := H.cover y hy
    let j : Fin (⌊w⌋₊+1) := ⟨⌊t⌋₊,Nat.lt_succ_of_le (Nat.floor_mono ht.2)⟩
    refine ⟨f (i,j),Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    apply (lipschitzWith_iff_dist_le_mul.mp (H.lip i) t ⌊t⌋₊).trans
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht.1)),NNReal.coe_one,one_mul]
    linarith [Nat.lt_floor_add_one t]

variable [MeasurableSpace Y] [BorelSpace Y]

include H in
theorem length :
    hausdorffMeasure 1 T ≤ ENNReal.ofReal (Fintype.card J*w) := by
  let S := fun i => H.arc i '' Icc 0 w
  have hc : T ⊆ ⋃ i, S i := by
    intro y hy
    obtain ⟨i,t,ht,rfl⟩ := H.cover y hy
    exact mem_iUnion.mpr ⟨i,t,ht,rfl⟩
  have he (i : J) : hausdorffMeasure 1 (S i) ≤ ENNReal.ofReal w := by
    simpa only [S,hausdorffMeasure_real,ENNReal.coe_one,ENNReal.one_rpow,one_mul,Real.volume_Icc,
      sub_zero] using (H.lip i).hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 1) (Icc 0 w)
  refine ((measure_mono hc).trans (measure_iUnion_fintype_le _ S)).trans
    ((Finset.sum_le_sum (fun i _ => he i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast]

end ArcCover

end KiwiLean.R412.Adaptive
