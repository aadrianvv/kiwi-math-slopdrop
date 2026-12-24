import KiwiLean.R398.CardyGridFaces

/-!
# The exceptional loci of the triangular interpolation

At every non-lattice point there is at most one possible exceptional
straight line in a sufficiently small neighborhood. This identifies
the precise local exceptional sets in the Morera gluing criterion.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

theorem integer_local {f : ℂ → ℝ} (hc : Continuous f) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, ∀ n : ℤ, f w = n → f z = n := by
  by_cases mem : f z ∈ Set.range ((↑) : ℤ → ℝ)
  · obtain ⟨m,hm⟩ := mem
    filter_upwards [hc.continuousAt.eventually (ball_mem_nhds (f z) zero_lt_one)]
      with w hw
    intro n eq
    rw [Real.dist_eq,eq,← hm] at hw
    have le : |n-m| < 1 := by exact_mod_cast hw
    rw [abs_lt] at le
    have same : n = m := by omega
    rw [same,hm]
  filter_upwards [hc.continuousAt.eventually
    (Real.isClosed_range_intCast.isOpen_compl.eventually_mem mem)] with w hw
  exact fun n eq => False.elim (hw ⟨n,eq.symm⟩)

theorem lattice {z : ℂ} {i j : ℤ} (x : X z = i) (y : Y z = j) :
    z ∈ Set.range center := by
  refine ⟨(i,j),?_⟩
  rw [← decode (center _),X_center,Y_center,← x,← y,decode]

theorem on_line {z v : ℂ} {r : ℝ} (vn : v ≠ 0) (eq : z = ↑r * v) : (z/v).im = 0 := by
  rw [eq,mul_div_cancel_right₀ _ vn,Complex.ofReal_im]

theorem lines {z : ℂ} (off : z ∉ Set.range center) :
    ∃ v : ℂ, v ≠ 0 ∧ ∀ᶠ w in 𝓝 z, ((w-z)/v).im ≠ 0 → offGrid w := by
  have one : sixty ≠ 0 := norm_ne_zero_iff.mp (sixty_norm.trans_ne one_ne_zero)
  have diff : 1-sixty ≠ 0 := by
    intro eq
    have h := congrArg Complex.re eq
    norm_num [sixty] at h
  have neary := integer_local Y.continuous z
  have nearx := integer_local X.continuous z
  have nearxy := integer_local (X.continuous.add Y.continuous) z
  by_cases cx : ∃ i : ℤ, X z = i
  · obtain ⟨i,hi⟩ := cx
    refine ⟨sixty,one,?_⟩
    filter_upwards [nearx,neary,nearxy] with w x y b
    intro wn
    refine ⟨?_,?_,?_⟩
    · intro n hn
      apply wn
      apply on_line (r := Y (w-z)) one
      have ex : X (w-z) = 0 := by rw [map_sub,hn,x n hn,sub_self]
      conv_lhs => rw [← decode (w-z),ex,Complex.ofReal_zero,zero_add]
    · exact fun n hn => off (lattice hi (y n hn))
    · intro n hn
      apply off
      apply lattice hi (j := n-i)
      rw [Int.cast_sub]
      linarith only [show X z + Y z = (n:ℝ) from b n hn,hi]
  by_cases cy : ∃ j : ℤ, Y z = j
  · obtain ⟨j,hj⟩ := cy
    refine ⟨1,one_ne_zero,?_⟩
    filter_upwards [nearx,neary,nearxy] with w x y b
    intro wn
    refine ⟨fun n hn => cx ⟨n,x n hn⟩,?_,?_⟩
    · intro n hn
      apply wn
      apply on_line (r := X (w-z)) one_ne_zero
      have ey : Y (w-z) = 0 := by rw [map_sub,hn,y n hn,sub_self]
      conv_lhs => rw [← decode (w-z),ey,Complex.ofReal_zero,zero_mul,add_zero]
      rw [mul_one]
    · intro n hn
      apply cx
      refine ⟨n-j,?_⟩
      rw [Int.cast_sub]
      linarith only [show X z + Y z = (n:ℝ) from b n hn,hj]
  refine ⟨1-sixty,diff,?_⟩
  filter_upwards [nearx,neary,nearxy] with w x y b
  intro wn
  refine ⟨fun n hn => cx ⟨n,x n hn⟩,fun n hn => cy ⟨n,y n hn⟩,?_⟩
  intro n hn
  apply wn
  apply on_line (r := X (w-z)) diff
  have sum : Y (w-z) = -X (w-z) := by
    rw [map_sub,map_sub]
    linarith only [show X z + Y z = (n:ℝ) from b n hn,hn]
  conv_lhs => rw [← decode (w-z),sum,Complex.ofReal_neg]
  ring

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
