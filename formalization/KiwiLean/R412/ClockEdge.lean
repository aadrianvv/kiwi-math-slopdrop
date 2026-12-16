import KiwiLean.R412.AlignedRadial
import KiwiLean.R412.SeamSign

/-!
# R412: the metric updates have unit graph steps

The base row controls the Bellman path cost in every carrier.
Together with the actual profile bounds, this gives the induction
for all earlier metrics. Individual norms and jumps are read from
the same LP solution, including in the fine and coarse nets.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet
open Threshold Bump Bump.Parameters Markers

variable {X I B L E : Type*} [Fintype L] [DecidableEq L] [Fintype X]
  {N M m : ℕ} {aux : X → Prop} {b : ℝ} {S : Sheet X I B L E N}
  {J : S.Columns ↪ Fin m} {y : Point m} {C : Clock X I M N m}
  (O : S.Aligned J aux b y C) {Δ : ℝ} {x z : X}

theorem Aligned.vector_step (hΔ : 1 ≤ Δ) (e : E)
    (hn : (S.ruler e).norm = 1000000*Δ) (ha : (S.ruler e).paired.Adj x z)
    (hd : |(S.ruler e).ρ x-(S.ruler e).ρ z| ≤ S.D) (a : Option (Fin (N+1))) :
    pdist (O.vector a e) x z ≤ 1 := by
  cases a with
  | none => exact S.radial_bound (by rw [one_mul]; exact hd)
  | some j =>
    exact (O.chain j e).eta_step _ (O.hs j) O.lam_pos O.pos _ hΔ hn.ge hd
      (fun i => ((O.valid.directions j e).scalar i).edge x z ha)

variable [DecidableEq X] {W : History X M}

include O in
theorem Aligned.delta_step (hw : C.Complete W) (h0 : ∀ u v, pdist (W.previous 0) u v = 0)
    (ha : S.graph.Adj x z) (hp : ∀ j ≤ N, pdist (C.profile j) x z ≤ 1)
    (j : ℕ) (hj : j ≤ N) : pdist (C.delta W j) x z ≤ 1 := by
  induction j with
  | zero =>
    have h := O.input.scales hj
    refine (C.level W 0).graph_step (W.colors 0) C.labels W.tower.fallback h.theta_pos.le
      h.level_pos _ ((h0 _ _).trans_le zero_le_one) (hp 0 hj) (fun t => ?_)
    apply (C.data.path_base _ hj _ _).trans
    rw [O.values,O.coor,O.scales]
    exact O.valid.main.edge _ hj _ _ ha
  | succ j ih =>
    have h := O.input.scales hj
    have hh : pdist (W.previous (j+1)) x z ≤ 1 := by
      rw [hw.next j hj]
      exact ih (Nat.le_of_succ_le hj)
    refine (C.level W (j+1)).graph_step (W.colors _) C.labels W.tower.fallback h.theta_pos.le
      h.level_pos _ hh (hp _ hj) (fun t => ?_)
    apply (C.data.path_base _ hj _ _).trans
    rw [O.values,O.coor,O.scales]
    exact O.valid.main.edge _ hj _ _ ha

omit [DecidableEq X] in
theorem metric_distance {D : PseudoMetricSpace X} {G : SimpleGraph X} (hg : G.Connected)
    (he : ∀ u v, G.Adj u v → pdist D u v ≤ 1) (x z : X) :
    pdist D x z ≤ gd G x z ∧ gd G x z ≤ Fintype.card X := by
  have hw {u v : X} (p : G.Walk u v) : pdist D u v ≤ p.length := by
    induction p with
    | nil => simp
    | @cons u v w h p ih =>
      rw [SimpleGraph.Walk.length_cons,Nat.cast_succ,add_comm]
      exact (pdist_tri _ _ v _).trans (add_le_add (he _ _ h) ih)
  obtain ⟨p,hp⟩ := hg.exists_walk_length_eq_dist x z
  exact ⟨(hw p).trans_eq (by rw [hp]; rfl),
    Nat.cast_le.mpr (hp ▸ ((p.isPath_of_length_eq_dist hp).length_lt).le)⟩

end KiwiLean.R412.Adaptive.Sheet
