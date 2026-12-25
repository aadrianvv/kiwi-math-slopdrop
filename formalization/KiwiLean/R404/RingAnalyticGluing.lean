import KiwiLean.R404.RingJointCompactRooms
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Glue uniform chart limits to a single normalized holomorphic map

A countable exhaustion is important here: different rooms, or two
different points, may not use different subsequences of lattice scales.
The map is only asserted to be analytic and one-to-one in the open disk.
No prime-end extension is being inferred. -/
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Filter
open scoped Topology NNReal BoundedContinuousFunction

def exhaustRadius (j : ℕ) : ℝ := 1-(1/2:ℝ)^j

theorem exhaust_lt_one (j : ℕ) : exhaustRadius j < 1 := by
  unfold exhaustRadius
  have p : 0 < (1/2:ℝ)^j := by positivity
  linarith

theorem exhaust_above {r : ℝ} (h : r < 1) : ∃ j, r < exhaustRadius j := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) (by norm_num : (1/2:ℝ)<1)
  exact ⟨j,by unfold exhaustRadius; linarith only [hj]⟩

theorem glue_room_limits (F : ℕ → ℂ → ℂ) (u : ℕ → ℕ)
    (A : (j : ℕ) → ℕ → closedBall (0:ℂ) (exhaustRadius j) →ᵇ ℂ)
    (Aeq : ∀ j n x, A j n x = F n x)
    (G : (j : ℕ) → closedBall (0:ℂ) (exhaustRadius j) →ᵇ ℂ)
    (lim : ∀ j, Tendsto (A j ∘ u) atTop (𝓝 (G j))) :
    ∃ H : ℂ → ℂ, TendstoLocallyUniformlyOn (F ∘ u) H atTop (ball 0 1) ∧
      ∀ j, TendstoUniformlyOn (F ∘ u) H atTop (closedBall 0 (exhaustRadius j)) := by
  classical
  let L (z w : ℂ) := Tendsto (fun n => F (u n) z) atTop (𝓝 w)
  let H (z : ℂ) := if h : ∃ w, L z w then h.choose else 0
  have read (j : ℕ) (x : closedBall (0:ℂ) (exhaustRadius j)) : L x (G j x) := by
    refine Metric.tendsto_atTop.mpr ?_
    intro ε ep
    obtain ⟨n,h⟩ := Metric.tendsto_atTop.mp (lim j) ε ep
    refine ⟨n,fun i hi => ?_⟩
    rw [← Aeq j (u i) x]
    exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt (h i hi)
  have heq (j : ℕ) (x : closedBall (0:ℂ) (exhaustRadius j)) : H x = G j x := by
    have e : ∃ w, L x w := ⟨_,read j x⟩
    change (if h : ∃ w, L x w then h.choose else 0) = _
    rw [dite_eq_left e]
    exact tendsto_nhds_unique e.choose_spec (read j x)
  have allU (j : ℕ) : TendstoUniformlyOn (F ∘ u) H atTop (closedBall 0 (exhaustRadius j)) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    obtain ⟨n,h⟩ := Metric.tendsto_atTop.mp (lim j) ε ep
    filter_upwards [eventually_ge_atTop n] with i hi
    intro x hx
    let xj : closedBall (0:ℂ) (exhaustRadius j) := ⟨x,hx⟩
    rw [show H x = G j xj from heq j xj, Function.comp_apply,
      ← Aeq j (u i) xj,dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist xj).trans_lt (h i hi)
  refine ⟨H,?_,allU⟩
  have union : (⋃ j : ℕ, ball (0:ℂ) (exhaustRadius j)) = ball 0 1 := by
    ext x; constructor
    · intro hx; obtain ⟨j,h⟩ := mem_iUnion.mp hx
      exact ball_subset_ball (exhaust_lt_one j).le h
    · intro hx; obtain ⟨j,hj⟩ := exhaust_above (mem_ball_zero_iff.mp hx)
      exact mem_iUnion.mpr ⟨j,mem_ball_zero_iff.mpr hj⟩
  rw [← union]
  exact tendstoLocallyUniformlyOn_iUnion (fun _ => isOpen_ball)
    fun j => ((allU j).mono ball_subset_closedBall).tendstoLocallyUniformlyOn

theorem normalized_holomorphic_limit {F : ℕ → ℂ → ℂ} {H : ℂ → ℂ} {u : ℕ → ℕ}
    (conv : TendstoLocallyUniformlyOn (F ∘ u) H atTop (ball 0 1))
    (holo : ∀ n, DifferentiableOn ℂ (F n) (ball 0 1))
    (zero : ∀ n, F n 0 = 0) (slope : ∀ n, deriv (F n) 0 = 1) :
    DifferentiableOn ℂ H (ball 0 1) ∧ H 0 = 0 ∧ deriv H 0 = 1 := by
  have hdiff : ∀ᶠ n in atTop, DifferentiableOn ℂ ((F ∘ u) n) (ball 0 1) :=
    Eventually.of_forall fun n => holo (u n)
  have atZero := conv.tendsto_at (mem_ball_self (x:=(0:ℂ)) zero_lt_one)
  have d0 := (conv.deriv hdiff isOpen_ball).tendsto_at (mem_ball_self (x:=(0:ℂ)) zero_lt_one)
  refine ⟨conv.differentiableOn hdiff isOpen_ball,?_,?_⟩
  · exact tendsto_nhds_unique atZero ((tendsto_const_nhds (x:=(0:ℂ))).congr (fun n => (zero (u n)).symm))
  · exact tendsto_nhds_unique d0 ((tendsto_const_nhds (x:=(1:ℂ))).congr (fun n => (slope (u n)).symm))

#print axioms glue_room_limits
#print axioms normalized_holomorphic_limit
end KiwiLean.R404.RingTransfer
