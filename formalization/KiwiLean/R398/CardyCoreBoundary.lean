import KiwiLean.R398.CardyCoreEdges

/-!
# Comparing physical mid-edges with boundary values

The boundary input concerns only the discrete observable: exact
side values, the four-midpoint identity, and a modulus between an
interior edge and a nearby boundary edge. The analytic function H
is tested only against interior edges at physical evaluation points.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

variable {V : Set Site}

structure BoundaryControl (D : Pointed V) (dom : Domain V) (z : Triple) (F : ℂ → ℂ)
    (ξ K : ℝ) : Prop where
  norm : ∀ u, InteriorMid V u → ‖F u‖ ≤ 1
  lines : ∀ (i : ℕ) (t : ℝ), Mid D t → OpenArc z i t → ∃ r : ℝ, F (D.edge t) = side i r
  fourth : F (D.edge (z 2)) = 1 + ↑(midQuad D dom z).prob * (τ-1)
  modulus : ∀ h : ℝ, radius V ^ (-Crosscut.exponent) ≤ h → h ≤ 1/100 →
    ∀ (u : ℂ), InteriorMid V u → ∀ (i : ℕ) (t : ℝ), Mid D t → OpenArc z i t →
      dist (D.relative u) (direction t) ≤ h → ‖F u-F (D.edge t)‖ ≤ K*h^ξ

def Tracks (D : Pointed V) (F H : ℂ → ℂ) (ξ J : ℝ) : Prop :=
  ∀ w ∈ closedBall (0:ℂ) 1, ∀ u, AtTile V (spot D ξ w) u →
    ‖H w-F u‖ ≤ J * radius V ^ (-sidePower ξ)

variable {D : Pointed V} {dom : Domain V} {z : Triple} {F H : ℂ → ℂ}
  {ξ K J m : ℝ}

theorem Budget.radius_cut (q : Budget ξ m) : m ^ (-Crosscut.exponent) ≤ shrinkage ξ m := by
  apply power_compare q.one
  unfold margin bias Crosscut.exponent
  linarith only [q.sub]

theorem Budget.shrink_pow (q : Budget ξ m) : (shrinkage ξ m)^ξ = m^(-sidePower ξ) := by
  rw [shrinkage,← rpow_mul q.mp.le,sidePower,neg_mul]

theorem Budget.inset_pow (q : Budget ξ m) : (inset ξ m)^ξ = m^(-innerPower ξ) := by
  rw [inset,← rpow_mul q.mp.le,innerPower,neg_mul]

theorem Budget.enlarge (q : Budget ξ m) {d : ℝ} (dp : 0 < d) :
    (4*d)^ξ ≤ 4*d^ξ := by
  rw [mul_rpow (by norm_num) dp.le]
  exact mul_le_mul_of_nonneg_right
    ((rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) q.sub).trans_eq (rpow_one _))
    (rpow_nonneg dp.le _)

theorem BoundaryControl.bound (f : BoundaryControl D dom z F ξ K)
    (q : Budget ξ (radius V)) (track : Tracks D F H ξ J) (jp : 0 ≤ J)
    {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1) : ‖H w‖ ≤ J+1 := by
  obtain ⟨u,e⟩ := zone_tile D q (spot_zone D q hw)
  have cap := (track w hw u e).trans
    (mul_le_of_le_one_right jp (rpow_le_one_of_one_le_of_nonpos q.one
      (neg_nonpos.mpr (side_pos q.pos).le)))
  exact (norm_le_norm_sub_add (H w) (F u)).trans (add_le_add cap (f.norm _ e.mid))

theorem BoundaryControl.detour (f : BoundaryControl D dom z F ξ K)
    (q : Budget ξ (radius V)) (track : Tracks D F H ξ J) (jp : 0 ≤ J) (kp : 0 ≤ K)
    {w : ℂ} (hw : w ∈ closedBall (0:ℂ) 1)
    {d t v : ℝ} (lo : shrinkage ξ (radius V) ≤ d) (hi : d ≤ inset ξ (radius V))
    (near : dist w (direction t) ≤ d) (adj : |v-t| ≤ shrinkage ξ (radius V))
    {i : ℕ} (mid : Mid D v) (arc : OpenArc z i v) :
    ‖H w-F (D.edge v)‖ ≤ (J+4*K)*d^ξ := by
  obtain ⟨u,e⟩ := zone_tile D q (spot_zone D q hw)
  have dp := q.dp.trans_le lo
  have cmp : dist (D.relative u) (direction v) ≤ 4*d := by
    have ch := (Boundary.upper v t).trans adj
    rw [dist_comm] at ch
    have tr := dist_triangle4 (D.relative u) (D.relative (spot D ξ w)) w (direction t)
    refine (dist_triangle _ (direction t) _).trans ?_
    linarith only [tr,ch,lo,dp,e.mesh D q,spot_near D q hw,near]
  have bd := f.modulus (4*d) (by linarith only [q.radius_cut,lo,dp])
    (by linarith only [q.tiny,hi]) u e.mid i v mid arc cmp
  have loc := track w hw u e
  rw [← q.shrink_pow] at loc
  have a := loc.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow q.dp.le lo q.pos.le) jp)
  have b := bd.trans (mul_le_mul_of_nonneg_left (q.enlarge dp) kp)
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F u) _).trans
    ((add_le_add a b).trans_eq (by ring))

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC
