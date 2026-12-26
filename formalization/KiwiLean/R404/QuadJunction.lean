import KiwiLean.R404.QuadColumn

/-! A junction is unique within each of the two end
triangles, by the two independent bisector equations. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
variable {w : Bool} {n : ℕ} {l h j : ℤ}

private theorem bisector {x y : Site} {z u : ℂ}
    (a : z ∈ tile x) (b : z ∈ tile y) (c : u ∈ tile x) (d : u ∈ tile y) :
    (z.re-u.re)*((center x).re-(center y).re) +
      (z.im-u.im)*((center x).im-(center y).im) = 0 := by
  have sq {p : ℂ} (e : p ∈ tile x) (f : p ∈ tile y) :
      (p.re-(center x).re)^2 + (p.im-(center x).im)^2 =
      (p.re-(center y).re)^2 + (p.im-(center y).im)^2 := by
    have eq := le_antisymm (e y) (f x)
    rw [Complex.dist_eq_re_im,Complex.dist_eq_re_im] at eq
    exact (Real.sqrt_inj (by positivity) (by positivity)).mp eq
  linarith only [sq a b,sq c d]

theorem unique (w : Bool) (n : ℕ) (j : ℤ) : (triangle w n j).Subsingleton := by
  rintro z ⟨a,b,c⟩ u ⟨d,e,f⟩
  have reel (i k : ℤ) : (center (i,k)).re = (i:ℝ)+k/2 := rfl
  have imag (i k : ℤ) : (center (i,k)).im = sqrt 3 * k/2 := rfl
  have real : z.re = u.re := by
    have ac := bisector a c d f
    have ab := bisector a b d e
    cases w <;> simp only [reel,imag,rise,innerX,outerX,Bool.false_eq_true,
      ite_true,ite_false] at ab ac <;> push_cast at ab ac <;> linarith only [ab,ac]
  apply Complex.ext real
  have bc := bisector b c e f
  simp only [reel,imag,real,sub_self,zero_mul,zero_add] at bc
  exact sub_eq_zero.mp ((mul_eq_zero.mp bc).resolve_right (by
    push_cast
    have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)
    linarith))

theorem Run.wall (a : Run w n l h) : Arc.Wall (sites n) (column w n l h) := by
  refine ⟨outside _ _ _ _,?_,?_⟩
  · have low := a.low
    have high := a.high
    have order := a.whole
    refine ⟨(innerX w n,l),(outerX w n,l),⟨?_,outside _ _ _ _ ⟨rfl,le_rfl,order⟩,?_⟩,
      rfl,le_rfl,order⟩
    · cases w <;> simp only [member,abs_le,innerX,rise,Bool.false_eq_true,
        ite_true,ite_false] at low high ⊢ <;> omega
    exact Or.inl ⟨by cases w <;> simp [innerX,outerX,abs_eq (by norm_num : (0:ℤ) ≤ 1)];omega,rfl⟩
  intro x hx y hy ne z hz
  have first := unique w n (l-1)
  have last := unique w n h
  rcases a.junction hx with p|p <;> rcases a.junction hy with q|q <;>
    rcases a.junction hz with r|r <;> first
      | exact Or.inl (first r p)
      | exact Or.inl (last r p)
      | exact Or.inr (first r q)
      | exact Or.inr (last r q)
      | exact (ne (first p q)).elim
      | exact (ne (last p q)).elim

#print axioms Run.wall
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
