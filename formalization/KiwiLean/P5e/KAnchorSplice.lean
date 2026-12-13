import KiwiLean.P5e.KAnchorBridge

namespace KiwiLean.P5e.KBonus
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open RestartD TubeD _root_.KiwiLean.P5e.Squash
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {d : ℕ}

open Bonus Metric

variable {Q : Direction d} {p C₀ H M : ℝ} {μ : ℝ → Measure (Ambient d)}
    {C : Cone.Corridor Q.K Q.v p C₀ μ} {k : ℕ} {r : ℝ≥0} {x y : Path d}

theorem GoodSteps.forward {τ : Path d → ℝ≥0∞}
    (h : GoodSteps Q τ x) {i j : ℕ} (hij : i ≤ j) :
    toEuclidean d (x (clock τ x j) - x (clock τ x i)) ∈ Q.K := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hij
  have hh := Q.cone.add_mem (h.path i m).rise
    (Q.cone.smul (m:ℝ) (Nat.cast_nonneg _) _ Q.inside)
  rwa [sub_add_cancel] at hh

abbrev reset (Q : Direction d) (x : Path d) (i : ℕ) :=
  (fresh (exitTime Q))^[i] x

theorem reset_shift (Q : Direction d) (hx : x 0 = 0) (i : ℕ) (s : ℝ≥0) :
    reset Q x i s = x (clock (exitTime Q) x i+s) - x (clock (exitTime Q) x i) := by
  rw [reset,iterate_fresh _ x hx,shift_apply]

theorem reset_end (Q : Direction d) (hx : x 0 = 0) (i : ℕ) :
    reset Q x i (exitTime Q (reset Q x i)).toNNReal =
      x (clock (exitTime Q) x (i+1)) - x (clock (exitTime Q) x i) := by
  rw [reset_shift Q hx,clock_succ]
  rfl

theorem GoodSteps.splice (h : GoodSteps Q (exitTime Q) x) (hx : x 0 = 0)
    {i j m : ℕ} (hij : i < j) (hjm : j < m)
    (hc : Compatible Q H (reset Q x i) (reset Q x j)) :
    4*H ≤ (score Q x (clock (exitTime Q) x 0) (clock (exitTime Q) x m) : ℝ) := by
  obtain ⟨s,t,n,hn,ht,ha,hu,hv⟩ := hc
  let T := clock (exitTime Q) x
  have hg := clock_mono (exitTime Q) x
  have hb : Anchored Q x (T j+s) (T j+t) n :=
    ha.reindex (φ := fun u => T j+u) (fun _ _ hle => add_le_add le_rfl hle) (x (T j))
      (fun z _ _ => by rw [reset_shift Q hx]; exact (sub_add_cancel _ _).symm)
  rw [reset_end Q hx,reset_shift Q hx] at hu hv
  have h₀ : Anchored Q x (T 0) (T j+s) 1 := by
    refine Anchored.single ((hg (Nat.zero_le j)).trans (le_add_of_nonneg_right bot_le)) ?_
    have hh := Q.cone.add_mem (Q.cone.add_mem (h.forward (Nat.zero_le i))
      (Q.cone.add_mem hu (h.forward (show i+1 ≤ j from hij)))) Q.inside
    have he : toEuclidean d (x (T j+s) - x (T 0))-Q.v =
        (toEuclidean d (x (T i)-x (T 0)) +
          ((toEuclidean d (x (T (i+1))-x (T i))-Q.v +
            (toEuclidean d (x (T j+s)-x (T j))-Q.v)) +
              toEuclidean d (x (T j)-x (T (i+1))))) + Q.v := by
      simp only [map_sub]
      abel
    rw [he]
    exact hh
  have h₁ : Anchored Q x (T j+t) (T m) 1 := by
    have hl : T j+t ≤ T (j+1) := by
      unfold T
      rw [clock_succ]
      exact add_le_add le_rfl ht
    refine Anchored.single (hl.trans (hg hjm)) ?_
    have hh := Q.cone.add_mem hv (h.forward (show j+1 ≤ m from hjm))
    have he : toEuclidean d (x (T m)-x (T j+t))-Q.v =
        toEuclidean d (x (T (j+1))-x (T j)) - toEuclidean d (x (T j+t)-x (T j))-Q.v +
          toEuclidean d (x (T m)-x (T (j+1))) := by
      simp only [map_sub]
      abel
    rw [he]
    exact hh
  have hh := ((h₀.append hb).append h₁).le_score
  exact hn.trans (Nat.cast_le.mpr ((show n ≤ 1+n+1 by omega).trans hh))

#print axioms GoodSteps.splice

end
end KiwiLean.P5e.KBonus
