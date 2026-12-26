import KiwiLean.R404.Dec26TwoBankLaw
import KiwiLean.R404.Dec26IncompatiblePanels

/-! Simultaneous genuine two-color crossing probabilities on one board.
The left terminals of the red family lie below the blue ones, and the
right terminals of the blue family lie below the red ones. Touching
ends, including equality at either wall, are allowed. There is no
independence between colors: opposite paths would intersect. -/
namespace KiwiLean.R404.Triangular.Drive.BankMeet
open MeasureTheory Set Filter KiwiLean.R404.MixedPanels
open scoped Topology Classical
noncomputable section

theorem original_colors_disjoint {a b l h s t p q S T P Q:ℤ} {c d:Bool}
    (wide:a<b) (tall:l<h) (op:c≠d) (left:p ≤ S) (right:Q ≤ t) (n:ℕ) (np:0<n):
    Disjoint (hit a b l h s t p q c n) (hit a b l h S T P Q d n):=by
  apply disjoint_left.mpr
  rintro ω ⟨x,hx,y,hy,f⟩ ⟨X,hX,Y,hY,g⟩
  have pos:0<(n:ℤ):=by exact_mod_cast np
  let G:=region a b l h c n ω
  let J:=region a b l h d n ω
  have sG:G⊆latticeAxisRectangle (a*n) (b*n) (l*n) (h*n):=inter_subset_left
  have sJ:J⊆latticeAxisRectangle (a*n) (b*n) (l*n) (h*n):=inter_subset_left
  obtain ⟨z,red,blue⟩:=interlaced_weak_meet (mul_lt_mul_of_pos_right wide pos)
    (mul_lt_mul_of_pos_right tall pos) sG sJ f g
    ((hx.2.trans (mul_le_mul_of_nonneg_right left pos.le)).trans hX.1)
    ((hY.2.trans (mul_le_mul_of_nonneg_right right pos.le)).trans hy.1)
  exact op (red.target_mem.2.symm.trans blue.target_mem.2)

theorem mixed_two_colors {ι ξ:Type*}(a b l h s t S T:ℤ)(c d:Bool)
    (p q:ι→ℤ)(P Q:ξ→ℤ)(wide:a<b)(tall:l<h)(op:c≠d)
    (left:∀i,p i ≤ S)(right:∀j,Q j ≤ t)
    (μ:Measure Config)[IsProbabilityMeasure μ]
    (red:∀i j,∃L:ℝ,Tendsto (fun n=>μ.real (hit a b l h s t (p i) (q j) c n)) atTop (𝓝 L))
    (blue:∀i j,∃L:ℝ,Tendsto (fun n=>μ.real (hit a b l h S T (P i) (Q j) d n)) atTop (𝓝 L))
    (Y N:Finset ι)(Z M:Finset ξ) :
    ∃v:ℝ,Tendsto (fun n=>μ.real (pattern a b l h s t p q c Y N n ∩
      pattern a b l h S T P Q d Z M n)) atTop (𝓝 v):=by
  let A:=fun i=>hit a b l h s t (p i) (q i) c
  let B:=fun i=>hit a b l h S T (P i) (Q i) d
  apply incompatible_atoms μ A B (fun j n=>hit_measurable a b l h S T (P j) (Q j) d n) _ _ _ Y N Z M
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np i j
    exact original_colors_disjoint wide tall op (left i) (right j) n np
  · exact patterns_from_opposite_prices _ _ _ _ _ _ _ _ _ wide tall μ red
  exact patterns_from_opposite_prices _ _ _ _ _ _ _ _ _ wide tall μ blue

#print axioms original_colors_disjoint
#print axioms mixed_two_colors
end
end KiwiLean.R404.Triangular.Drive.BankMeet
