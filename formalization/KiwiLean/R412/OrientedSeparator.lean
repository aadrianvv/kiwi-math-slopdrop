import KiwiLean.R412.ForbiddenCharge
import KiwiLean.R412.StarContinuity

/-!
# R412 §7: forbidden-point comparison in both orientations

When the assigned edge is on the far side of the stored root orientation,
the test coordinate is saturated at its upper (rather than lower) end.
One must use the reverse score and reverse comparison; the rooted
balancing problem itself need not be changed.
-/

set_option autoImplicit false
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V E J : Type*} (T : SplitTree V E) [Fintype E]
  {o : V} {leaf : J → V} {e g : E} {x : E → ℝ} {p : V → ℝ} {b : Bool} {M k : ℝ}

theorem far_projection (hg : T.inSide e true g) (t : ℝ) :
    T.project e (T.onEdge g t) = T.cost e := by
  have hne : g ≠ e := by
    rintro rfl
    have hh := hg.1
    rw [T.start] at hh
    contradiction
  rw [project,T.shift_other_edge hne,hg.1,ite_eq_left rfl]
  ring

variable [Fintype J]

theorem far_charge (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hM : 0 ≤ M)
    (hx : T.point o leaf x p) (hpos : 0 < T.cost e)
    (hg : T.inSide e true g) (he : p (T.u g) + p (T.v g) = T.cost g)
    (hfar : T.suppressed e false x)
    (hnear : ∀ f, T.inSide e true f → T.directed x (T.v e) f ≤ M) :
    T.cost e - x e ≤ k*M := by
  obtain ⟨w,hw⟩ := T.raw_exists hl x e
  have hproj := T.project_raw ho hx hw
  obtain ⟨_,_,_,hp⟩ := hx
  rw [T.on_edge_of_sum hp.vector he,T.far_projection hg] at hproj
  have hn : T.cost e ≤ w := by
    have hh : T.cost e ≤ max 0 (min (T.cost e) w) := hproj.le
    exact (le_max_iff.mp hh).resolve_left (not_le_of_gt hpos) |>.trans (min_le_right _ _)
  obtain ⟨X,Y,hX,hY,rfl⟩ := hw
  rw [T.side_zero hfar hX] at hn
  linarith [T.side_upper hk hM (e := e) (b := true) hnear hY]

theorem oriented_charge (ho : ∀ f, T.side f o = false) (hl : T.spans leaf)
    (hk : (Fintype.card E:ℝ) ≤ k) (hM : 0 ≤ M)
    (hx : T.point o leaf x p) (hpos : 0 < T.cost e)
    (hg : T.inSide e b g) (he : p (T.u g) + p (T.v g) = T.cost g)
    (hfar : T.suppressed e (!b) x)
    (hnear : ∀ f, T.inSide e b f → T.directed x (T.endAt e b) f ≤ M) :
    T.directed x (T.endAt e b) e ≤ k*M := by
  rw [directed,T.side_endAt]
  cases b with
  | false => exact T.near_charge ho hl hk hM hx hpos hg he hfar hnear
  | true => exact T.far_charge ho hl hk hM hx hpos hg he hfar hnear

end KiwiLean.R412.SplitTree
