
import KiwiLean.R404.TriangularRectRSWGlue
import KiwiLean.R404.TriangularSharedTrialReference

/-! A crossing between the two literal vertical sides of a
thin rectangle starts in the inner equilateral disk and
ends in the exterior of the outer one. This handles the
unconditioned macroscopic disk-arm lower-bound port. -/

namespace KiwiLean.R404.Triangular.RectPivotal

open Set Real MeasureTheory
open scoped ENNReal Classical
noncomputable section

theorem horizontalRect_subset_located_diskArm {R a b e : ℝ} (R0 : 0<R)
    (z : PhysicalPlane) (c : Site) (close : dist (scaledEquilateral R c) z ≤ e) {w n : ℕ}
    (inner : (n:ℝ)/R+e≤a) (outer : b+e≤(w:ℝ)/(2*R)) :
    horizontalRect c.1 c.2 w n ⊆ locatedDiskArm R z a b := by
  rintro ω ⟨l,r,hl,hr,p⟩
  have lp : l∈axisRectangle c.1 c.2 w n := p.1.2
  have h0 : (l-c).1=0 := by
    change l.1-c.1=0
    omega
  have hlow : 0≤(l-c).2 := by
    have H := lp.2.1
    change c.2≤l.2 at H
    change 0≤l.2-c.2
    omega
  have hhi : (l-c).2≤(n:ℤ) := by
    have H := lp.2.2
    change l.2≤c.2+(n:ℤ) at H
    change l.2-c.2≤(n:ℤ)
    omega
  have left : euclideanRadius (l-c)≤(n:ℝ) := by
    have sx := euclideanRadius_sq (l-c)
    simp only [h0,Int.cast_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul,zero_add] at sx
    have sy : ((l-c).2:ℝ)≤(n:ℝ) := by exact_mod_cast hhi
    have sz : 0≤((l-c).2:ℝ) := by exact_mod_cast hlow
    apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    change euclideanRadius (l-c)^2≤(n:ℝ)^2
    rw [sx]
    exact (sq_le_sq₀ sz (Nat.cast_nonneg _)).mpr sy
  have right : (w:ℝ)≤2*euclideanRadius (r-c) := by
    refine le_trans ?_ (latticeRadius_le_twice_euclidean _)
    change (w:ℝ)≤((max (r.1-c.1).natAbs (r.2-c.2).natAbs:ℕ):ℝ)
    have h : (r.1-c.1).natAbs=w := by omega
    have H : w≤max (r.1-c.1).natAbs (r.2-c.2).natAbs := by
      rw [h]
      exact le_max_left _ _
    exact_mod_cast H
  refine ⟨l,?_,r,?_,p.mono inter_subset_left⟩
  · change dist (scaledEquilateral R l) z≤a
    have H := dist_triangle (scaledEquilateral R l) (scaledEquilateral R c) z
    rw [dist_scaledEquilateral_eq R0] at H
    exact H.trans ((add_le_add (div_le_div_of_nonneg_right left R0.le) close).trans inner)
  · change b≤dist (scaledEquilateral R r) z
    have H := dist_triangle (scaledEquilateral R r) z (scaledEquilateral R c)
    rw [dist_scaledEquilateral_eq R0,dist_comm z (scaledEquilateral R c)] at H
    have ht : (w:ℝ)/(2*R)≤euclideanRadius (r-c)/R := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
        (by linarith only [right])) R0.le
    linarith only [H,ht,close,outer]

theorem StripWindow.located_arm_lower {p : Set.Icc (0:ℝ) 1} {q : ℝ} {m : ℕ}
    (H : StripWindow p q m) (hm : 1≤m)
    {R a b e : ℝ} (R0 : 0<R) (z : PhysicalPlane) (c : Site)
    (close : dist (scaledEquilateral R c) z≤e) {w n j : ℕ}
    (inner : (n:ℝ)/R+e≤a) (outer : b+e≤(w:ℝ)/(2*R))
    (hw : 0<w) (hn : 0<n) (aspect : w≤j*n) (range : w≤j*m) :
    q^(2*j+1) ≤ (siteLaw p).real (locatedDiskArm R z a b) :=
  (H.horizontal hm c.1 c.2 hw hn aspect range).trans
    (measureReal_mono (horizontalRect_subset_located_diskArm R0 z c close inner outer))

#print axioms StripWindow.located_arm_lower

end
end KiwiLean.R404.Triangular.RectPivotal

