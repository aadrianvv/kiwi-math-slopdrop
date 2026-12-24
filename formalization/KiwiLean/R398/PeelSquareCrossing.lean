import KiwiLean.R398.PeelSquareSign
import KiwiLean.R398.PeelSquareCoordinates

/-!
# Transverse intersection of the radial and boundary paths in the disk

The black path runs between the two outer circular arcs, the white
path across the layer. The paths need not be simple or piecewise smooth.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

namespace Banks

theorem hit {w b : ℝ → ℂ} (cw : Continuous w) (cb : Continuous b)
    (wi : ∀ t, ‖w t‖ < 1) (bi : ∀ t, ‖b t‖ ≤ 1)
    (wr : ∀ t, chord (w t) ∈ Ioo (0:ℝ) 2) (br : ∀ t, chord (b t) ∈ Ioo (0:ℝ) 2)
    (first : ∀ t, chord (w 0) < chord (b t)) (last : ∀ t, chord (b t) < chord (w 1))
    (low : level (b 0) = -1) (high : level (b 1) = 1) : ∃ t s, b t = w s := by
  have lw : Continuous (fun t => level (w t)) :=
    level_cont.comp_continuous cw wr
  have lb : Continuous (fun t => level (b t)) :=
    level_cont.comp_continuous cb br
  let F : ℝ × ℝ → ℂ := fun p => ↑(chord (b p.2) - chord (w p.1)) +
    ↑(level (b p.2) - level (w p.1))*Complex.I
  have cont : Continuous F :=
    ((Complex.continuous_ofReal.comp (((chord_cont.comp cb).comp continuous_snd).sub
      ((chord_cont.comp cw).comp continuous_fst))).add
        ((Complex.continuous_ofReal.comp
          ((lb.comp continuous_snd).sub (lw.comp continuous_fst))).mul continuous_const))
  have re (x y : ℝ) : (F (x,y)).re = chord (b y) - chord (w x) := by simp [F]
  have im (x y : ℝ) : (F (x,y)).im = level (b y) - level (w x) := by simp [F]
  obtain ⟨⟨s,t⟩,eq⟩ := square cont
    (by intro t;rw [re];exact sub_pos.mpr (first t))
    (by intro t;rw [re];exact sub_neg.mpr (last t))
    (by intro s;rw [im,low];exact sub_neg.mpr (abs_lt.mp (level_lt (wi s))).1)
    (by intro s;rw [im,high];exact sub_pos.mpr (abs_lt.mp (level_lt (wi s))).2)
  have x := re s t
  have y := im s t
  rw [eq,Complex.zero_re] at x
  rw [eq,Complex.zero_im] at y
  exact ⟨t,s,separate (bi t) (wi s).le (br t) (sub_eq_zero.mp x.symm) (sub_eq_zero.mp y.symm)⟩

end Banks
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
