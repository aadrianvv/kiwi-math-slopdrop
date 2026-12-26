import KiwiLean.R404.Dec26OrdinaryPhysicalOrientedLoops
import Mathlib.Topology.MetricSpace.Bounded

/-! Away from a finite set of genuine directed honeycomb edges, the
entire interpolated physical segment avoids a prescribed compact planar
set. This is uniform in the segment parameter, at any fixed mesh.
There is no angular, amplitude or stochastic hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set Filter Metric Topology KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open scoped Topology

theorem tri_close (e : Step) :
    |(triCoords (first e)).1-(e.1.1.1:ℝ)|≤1 ∧ |(triCoords (first e)).2-(e.1.1.2:ℝ)|≤1 := by
  obtain ⟨⟨⟨x,y⟩,i⟩,b⟩ := e
  cases b <;> fin_cases i <;>
    norm_num [triCoords,coords_triangle,first,triAt,sideShift,east,north,abs_le] <;> constructor <;> linarith

def axialInterp (e : Step) (u : ℝ) := interp (triCoords (first e)) (triCoords (last e)) u

theorem axial_close (e : Step) (u : ℝ) (up : 0≤u) (uq : u≤1) :
    |(axialInterp e u).1-e.1.1.1|≤1 ∧ |(axialInterp e u).2-e.1.1.2|≤1 := by
  have one := tri_close e
  have two := tri_close (reverse e)
  have convex {x y s : ℝ} (a : |x-s| ≤ 1) (b : |y-s|≤1) :
      |(1-u)*x+u*y-s| ≤ 1 := by
    obtain ⟨al,ah⟩ := abs_le.mp a
    obtain ⟨bl,bh⟩ := abs_le.mp b
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr uq) (sub_nonneg.mpr al),
        mul_nonneg up (sub_nonneg.mpr bl)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr uq) (sub_nonneg.mpr ah),
        mul_nonneg up (sub_nonneg.mpr bh)]
  exact ⟨convex one.1 two.1,convex one.2 two.2⟩

def axes (R : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (R*z.1-R*z.2/Real.sqrt 3,2*R*z.2/Real.sqrt 3)
theorem axes_source {R : ℝ} (rp : 0<R) (e : Step) (u : ℝ) :
    axes R (sourceDraw R id e u) = axialInterp e u := by
  have sq : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  simp only [axes,sourceDraw,axialInterp,interp,cart,id_eq,Prod.mk.injEq]
  constructor <;> field_simp [rp.ne',sq]; ring

theorem finite_edges_near_compact {R : ℝ} (rp : 0<R) {K : Set (ℝ × ℝ)} (hk : IsCompact K) :
    ∃ B : Set Step, B.Finite ∧ ∀ e ∉ B, ∀ u ∈ Icc (0:ℝ) 1, sourceDraw R id e u ∉ K := by
  have ck : IsCompact (axes R '' K) := hk.image (by unfold axes; fun_prop)
  obtain ⟨r, hr⟩ := ck.isBounded.subset_ball (0:ℝ×ℝ)
  obtain ⟨N,hn⟩ := exists_nat_gt (r+1)
  let square : Set Site := Set.Icc (-(N:ℤ)) N ×ˢ Set.Icc (-(N:ℤ)) N
  let B : Set Step := (square ×ˢ (univ : Set (Fin 3))) ×ˢ (univ : Set Bool)
  refine ⟨B,(((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).prod finite_univ).prod finite_univ,?_⟩
  intro e no u hu hit
  have inside := hr (mem_image_of_mem (axes R) hit)
  rw [axes_source rp] at inside
  change dist (axialInterp e u) (0:ℝ×ℝ) < r at inside
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff] at inside
  have one := abs_lt.mp inside.1
  have two := abs_lt.mp inside.2
  obtain ⟨x,y⟩ := axial_close e u hu.1 hu.2
  obtain ⟨xl,xh⟩ := abs_le.mp x
  obtain ⟨yl,yh⟩ := abs_le.mp y
  change -r < (axialInterp e u).1-0 ∧ (axialInterp e u).1-0 < r at one
  change -r < (axialInterp e u).2-0 ∧ (axialInterp e u).2-0 < r at two
  have box (v : ℝ) (i : ℤ) (a : -r < v-0 ∧ v-0 < r)
      (b : -1 ≤ v-i) (c : v-i ≤ 1) : i ∈ Set.Icc (-(N:ℤ)) N := by
    have low : -(N:ℝ) ≤ i := by linarith only [a.1,c,hn]
    have hi : (i:ℝ) ≤ N := by linarith only [a.2,b,hn]
    constructor
    · exact_mod_cast low
    · exact_mod_cast hi
  have sx := box _ _ one xl xh
  have sy := box _ _ two yl yh
  exact no ⟨⟨⟨sx,sy⟩,trivial⟩,trivial⟩

theorem far_edges_escape {X : Type*} [PseudoMetricSpace X] {embed : (ℝ × ℝ)→X} {inf : X}
    (outside : Tendsto embed (cocompact (ℝ×ℝ)) (𝓝 inf)) {R : ℝ} (rp : 0<R) {ε : ℝ} (ep : 0<ε) :
    ∃ B : Set Step, B.Finite ∧ ∀ e ∉ B, ∀ u ∈ Icc (0:ℝ) 1, dist (sourceDraw R embed e u) inf < ε := by
  obtain ⟨K,kc,far⟩ := hasBasis_cocompact.mem_iff.mp (outside (ball_mem_nhds inf ep))
  obtain ⟨B,hB,miss⟩ := finite_edges_near_compact rp kc
  exact ⟨B,hB, fun e he u hu => far (miss e he u hu)⟩

#print axioms far_edges_escape
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end
