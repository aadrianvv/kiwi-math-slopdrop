import KiwiLean.P5e.ConeMesh
import KiwiLean.P5e.OrderedLimit

/-! The finite register follows the actual continuous path up to a
sampled stopping point. This is purely deterministic. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory Metric Filter
open scoped Topology
noncomputable section

def track (s : ℝ) (b : ℂ) (X : ℝ → Plane) (t : ℝ) :=
  (s:ℂ) + b * point (X t - X 0)

theorem point_cont : Continuous point := by
  have he : point = fun x ↦ (x.1 : ℂ) + (x.2 : ℂ)*Complex.I := by
    funext x
    apply Complex.ext <;> simp [point]
  rw [he]
  fun_prop

theorem track_cont {X : ℝ → Plane} (hc : Continuous X) (s : ℝ) (b : ℂ) :
    Continuous (track s b X) :=
  continuous_const.add (continuous_const.mul (point_cont.comp (hc.sub continuous_const)))

theorem track_zero (s : ℝ) (b : ℂ) (X : ℝ → Plane) : track s b X 0 = s := by
  rw [track,sub_self,show point 0 = 0 by rfl,mul_zero,add_zero]

theorem track_diff (s : ℝ) (b : ℂ) (X : ℝ → Plane) (N j : ℕ) :
    track s b X (((j:ℝ)+1)/N) - track s b X ((j:ℝ)/N) =
      b * point (delta j (sample N X)) := by
  rw [track,track,add_sub_add_left_eq_sub,← mul_sub]
  congr 1
  apply Complex.ext <;> simp [point,delta,sample]

namespace Game
variable {s ε : ℝ} {b : ℂ} (A : Game s ε b) {X : ℝ → Plane} {N : ℕ}

def Fine (N : ℕ) (Z : ℝ → ℂ) := ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ u ∈ Set.Icc (0:ℝ) 1,
  dist t u ≤ (N:ℝ)⁻¹ → dist (Z t) (Z u) ≤ A.rad

theorem fine_eventually {Z : ℝ → ℂ} (hc : Continuous Z) :
    ∀ᶠ N in atTop, A.Fine N Z := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Set.Icc (0:ℝ) 1) hc.continuousOn
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuousOn_iff.mp hu A.rad A.rad_pos
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)] with N hN
  exact fun _ ht _ hu hh ↦ (hδ _ ht _ hu (hh.trans_lt hN)).le

theorem locked (Y : Trajectory) {i j : ℕ} (hj : j ≤ i) (hx : A.reg.run Y j ∉ core ε) :
    A.reg.run Y i = A.reg.run Y j := by
  induction i, hj using Nat.le_induction with
  | base => rfl
  | succ i _ ih => rw [Register.run,ih,Register.advance,ite_eq_right (show A.reg.run Y j ∉ A.reg.safe from hx)]

theorem trace (hn : 0 < N) (hf : A.Fine N (track s b X)) {i : ℕ} (hi : i ≤ N) :
    ∃ j ≤ i, A.reg.run (sample N X) i = track s b X ((j:ℝ)/N) ∧
      (j = i ∨ track s b X ((j:ℝ)/N) ∉ core ε) ∧
      ∀ t ∈ Set.Icc (0:ℝ) ((j:ℝ)/N), 0 < margin (track s b X t) := by
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  induction i with
  | zero =>
    refine ⟨0,le_rfl,?_,Or.inl rfl,?_⟩
    · simp [Register.run,reg,track_zero]
    · intro t ht
      have he : t = 0 := by simpa using ht
      rw [he,track_zero]
      exact A.start_mem.1
  | succ i ih =>
    obtain ⟨j,hj,hz,hk,hpfx⟩ := ih (by omega)
    by_cases hw : track s b X ((j:ℝ)/N) ∈ core ε
    · have hji := hk.resolve_right (not_not.mpr hw)
      subst j
      have he : ((i:ℝ)+1)/N ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
      have hd : ((i:ℝ)+1)/N = (i:ℝ)/N + (N:ℝ)⁻¹ := by rw [add_div,one_div]
      have hv : 0 < (N:ℝ)⁻¹ := by positivity
      have hl (t : ℝ) (ht : (i:ℝ)/N ≤ t) (hu : t ≤ ((i:ℝ)+1)/N) :
          dist (track s b X t) (track s b X ((i:ℝ)/N)) ≤ A.rad := by
        refine hf t ⟨le_trans (by positivity) ht,hu.trans he⟩ _
          ⟨by positivity,by linarith⟩ ?_
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht)]
        linarith only [hd,hu]
      have hm := hl _ (by rw [hd]; exact le_add_of_nonneg_right hv.le) le_rfl
      rw [dist_eq_norm,track_diff] at hm
      refine ⟨i+1,le_rfl,?_,Or.inl rfl,?_⟩
      · rw [Register.run,hz,Register.advance,ite_eq_left (show
          track s b X ((i:ℝ)/N) ∈ A.reg.safe from hw)]
        change _ + jump b A.rad _ = _
        rw [jump,ite_eq_left hm,← track_diff,Nat.cast_succ,add_comm,sub_add_cancel]
      · intro t ht
        rw [Nat.cast_succ] at ht
        rcases le_total t ((i:ℝ)/N) with h|h
        · exact hpfx t ⟨ht.1,h⟩
        · exact (A.valid _ hw (mem_closedBall.mpr (hl t h ht.2))).1
    · refine ⟨j,by omega,?_,Or.inr hw,hpfx⟩
      exact (A.locked _ (Nat.le_succ i) (by rwa [hz])).trans hz

#print axioms trace
end Game
end
end KiwiLean.P5e.Wedge