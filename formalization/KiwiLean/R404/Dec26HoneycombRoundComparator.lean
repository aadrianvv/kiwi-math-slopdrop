import KiwiLean.R404.Dec26HoneycombRoundedBoard

/-! A floor/ceiling enclosing honeycomb polygon competes with the SAME
four marked, positively traversed affine sides at every mesh. The error
is in the parametric metric, not merely Hausdorff on its image. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
open Set unitInterval KiwiLean.R404.OrdinaryPolygon
open scoped unitInterval

def exactPath (a b : ℝ × ℝ) (s : Side) :
    Path (physical 1 (exactCorner a b s)) (physical 1 (exactCorner a b s.next)) where
  toFun := fun t => physical 1 (mix t (exactCorner a b s) (exactCorner a b s.next))
  continuous_toFun := (physical_continuous 1).comp (by unfold mix; fun_prop)
  source' := by simp [mix]
  target' := by simp [mix]

private theorem pair_corner_mix {R A B a b t : ℝ} (p : 0 ≤ t) (q : t ≤ 1)
    (l : |A-R*a| ≤ 1) (r : |B-R*b| ≤ 1) :
    |(1-t)*A+t*B-R*((1-t)*a+t*b)| ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp l
  obtain ⟨rl,ru⟩ := abs_le.mp r
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr hl),mul_nonneg p (sub_nonneg.mpr rl)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr hu),mul_nonneg p (sub_nonneg.mpr ru)]

private theorem scaled_cart_error {R : ℝ} (rp : 0 < R) (u v : ℝ × ℝ)
    (hx : |u.1-R*v.1|≤1) (hy : |u.2-R*v.2|≤1) :
    dist (physical R u) (physical 1 v) ≤ 2/R := by
  obtain ⟨xl,xh⟩ := abs_le.mp hx
  obtain ⟨yl,yh⟩ := abs_le.mp hy
  have sq := Real.sqrt_nonneg (3:ℝ)
  have bd : Real.sqrt 3 ≤ 2 := by nlinarith only [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  simp only [physical,div_one]
  constructor
  · rw [div_sub' rp.ne',abs_div,abs_of_pos rp]
    apply div_le_div_of_nonneg_right _ rp.le
    apply abs_le.mpr
    constructor <;> linarith only [xl,xh,yl,yh]
  · rw [div_sub' rp.ne',abs_div,abs_of_pos rp]
    apply div_le_div_of_nonneg_right _ rp.le
    apply abs_le.mpr
    constructor <;> nlinarith only [mul_nonneg sq (sub_nonneg.mpr yl),mul_nonneg sq (sub_nonneg.mpr yh),bd]

theorem rounded_side (R : ℝ) (rp : 0<R) (a b : ℝ × ℝ) (ab : a.1≤b.1 ∧ a.2≤b.2)
    (s : Side) (t : I) :
    dist (zigPath R rp (outerBoard R a b) s (outer_ordered ab rp).1 (outer_ordered ab rp).2 t)
      (exactPath a b s t) ≤ 5/R := by
  let D := outerBoard R a b
  obtain ⟨w,h⟩ := outer_ordered ab rp
  have one := (side_comparator R rp D s w h).2.2 t
  change dist (physical R (zig D s t)) (physical 1 (mix t (exactCorner a b s) (exactCorner a b s.next))) ≤ _
  apply (dist_triangle _ (physical R (straight D s t)) _).trans
  refine (add_le_add one ?_).trans (show 3/R+2/R≤5/R by exact le_of_eq (by ring))
  rw [straight_as_side D s w h]
  have A := outer_corner_error R a b s
  have B := outer_corner_error R a b s.next
  exact scaled_cart_error rp _ _ (pair_corner_mix t.2.1 t.2.2 A.1 B.1)
    (pair_corner_mix t.2.1 t.2.2 A.2 B.2)

theorem rounded_four_wall_competitor (R : ℝ) (rp : 0<R) (a b : ℝ × ℝ) (ab : a.1≤b.1 ∧ a.2≤b.2) :
    let Z := fun s => zigPath R rp (outerBoard R a b) s (outer_ordered ab rp).1 (outer_ordered ab rp).2
    let P := exactPath a b
    ∀ t : I, dist (four_walls (Z .south) (Z .east) (Z .north) (Z .west) t)
      (four_walls (P .south) (P .east) (P .north) (P .west) t) ≤ 5/R := by
  apply four_walls_close <;> exact rounded_side R rp a b ab _

#print axioms rounded_four_wall_competitor
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.RectRim
end

