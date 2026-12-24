import KiwiLean.R404.Dec24SchoenfliesLatticePathForward
import KiwiLean.R404.Dec24RectangleTraceSides
import KiwiLean.R404.Dec24SchoenfliesCapArc
import KiwiLean.R404.Dec24SchoenfliesInsideBox
import KiwiLean.R404.Dec24OpenConnectedPath

/-! The two genuine Jordan curves obtained by closing the actual
horizontal crossing along the upper/lower walls of a taller band. -/
noncomputable section
namespace KiwiLean.R404.Triangular.SchoenfliesGraph
open Set Function Schoenflies
open scoped Classical

@[simp] theorem chart_symm_zero (p : Plane) : chart.symm p 0 = p.1 := by
  simp [chart, GPSArc.schoenfliesCartesianChart]
@[simp] theorem chart_symm_one (p : Plane) : chart.symm p 1 = p.2 := by
  simp [chart, GPSArc.schoenfliesCartesianChart]
@[simp] theorem chart_fst (p : DPlane) : (chart p).1 = p 0 := by
  simp [chart, GPSArc.schoenfliesCartesianChart]
@[simp] theorem chart_snd (p : DPlane) : (chart p).2 = p 1 := by
  simp [chart, GPSArc.schoenfliesCartesianChart]

variable {s : ℕ} (r : RectangleCrossing s)
def nativeTrace : Set DPlane := chart.symm '' r.trace
def leftY : ℝ := (r.path 0).2
def rightY : ℝ := (r.path (Fin.last (r.length+1))).2

theorem left_point : point (r.path 0) = Schoenflies.Plane.mk (s:ℝ) (leftY r) := by
  ext i; fin_cases i
  · change chart.symm (sitePoint (r.path 0)) 0 = _
    rw [chart_symm_zero]; change ((r.path 0).1:ℝ) = s
    exact_mod_cast r.left
  · change chart.symm (sitePoint (r.path 0)) 1 = _
    rw [chart_symm_one]; rfl

theorem right_point : point (r.path (Fin.last (r.length+1))) = Schoenflies.Plane.mk (2*(s:ℝ)) (rightY r) := by
  ext i; fin_cases i
  · change chart.symm (sitePoint (r.path (Fin.last (r.length+1)))) 0 = _
    rw [chart_symm_zero]; change ((r.path (Fin.last (r.length+1))).1:ℝ) = 2*s
    exact_mod_cast r.right
  · change chart.symm (sitePoint (r.path (Fin.last (r.length+1)))) 1 = _
    rw [chart_symm_one]; rfl

theorem leftY_bounds : -(3*(s:ℝ)) ≤ leftY r ∧ leftY r ≤ 3*(s:ℝ) := by
  unfold leftY; exact_mod_cast (r.inside 0).2

theorem rightY_bounds : -(3*(s:ℝ)) ≤ rightY r ∧ rightY r ≤ 3*(s:ℝ) := by
  unfold rightY; exact_mod_cast (r.inside (Fin.last (r.length+1))).2

theorem nativeTrace_bounds {x : DPlane} (hx : x∈nativeTrace r) :
    (s:ℝ) ≤ x 0 ∧ x 0 ≤ 2*s ∧ -(3*(s:ℝ)) ≤ x 1 ∧ x 1 ≤ 3*s := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hB := r.trace_subset_exteriorBand hp
  have hv := r.trace_vertical_bounds hp
  simpa only [chart_symm_zero,chart_symm_one] using And.intro hB.1 (And.intro hB.2 hv)

theorem nativeTrace_left {x : DPlane} (hs : 0 < s) (hx : x∈nativeTrace r) (he : x 0=(s:ℝ)) :
    x = point (r.path 0) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact congrArg chart.symm (r.trace_left_contact hs hp (by simpa using he))

theorem nativeTrace_right {x : DPlane} (hs : 0 < s) (hx : x∈nativeTrace r) (he : x 0=2*(s:ℝ)) :
    x = point (r.path (Fin.last (r.length+1))) := by
  obtain ⟨p,hp,rfl⟩ := hx
  exact congrArg chart.symm (r.trace_right_contact hs hp (by simpa using he))

def cappedCurve (H : ℝ) : Set DPlane := nativeTrace r ∪ GPSArc.capArc (s:ℝ) (2*s) (leftY r) (rightY r) H

theorem cappedCurve_separating (hs : 0 < s) {H : ℝ} (hH : H < -(3*(s:ℝ)) ∨ 3*(s:ℝ)<H) :
    IsSeparating (cappedCurve r H) := by
  have hyL := leftY_bounds r
  have hyR := rightY_bounds r
  have hLR : (s:ℝ) ≠ 2*s := by
    have Hs : (0:ℝ)<s := by exact_mod_cast hs
    linarith
  have ha : leftY r ≠ H := by rcases hH with h|h <;> linarith [hyL.1,hyL.2]
  have hb : H ≠ rightY r := by rcases hH with h|h <;> linarith [hyR.1,hyR.2]
  have P := (rectangle_actual_arc r).1
  have A := GPSArc.capArc_isArcBetween hLR ha hb
  rw [← left_point r,←right_point r] at A
  apply jordan_curve_theorem (IsJordanCurve.of_two_arcs P A.reverse ?_)
  intro x hx hA
  rcases GPSArc.mem_capArc.mp hA with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact Or.inl (nativeTrace_left r hs hx h)
  · have hb := nativeTrace_bounds r hx
    rcases hH with hh|hh <;> linarith [hb.2.2.1,hb.2.2.2]
  · exact Or.inr (nativeTrace_right r hs hx h)

theorem cappedCurve_bounds_x (_hs : 0 < s) {H : ℝ} {x : DPlane} (hx : x∈cappedCurve r H) :
    (s:ℝ) ≤ x 0 ∧ x 0 ≤ 2*s := by
  rcases hx with hx|hx
  · exact ⟨(nativeTrace_bounds r hx).1,(nativeTrace_bounds r hx).2.1⟩
  · exact GPSArc.capArc_coord0 (by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith) hx

theorem cappedCurve_bounds_top (_hs : 0 < s) {x : DPlane} (hx : x∈cappedCurve r (4*(s:ℝ))) :
    -(3*(s:ℝ)) ≤ x 1 ∧ x 1 ≤ 4*s := by
  rcases hx with hx|hx
  · exact ⟨(nativeTrace_bounds r hx).2.2.1,(nativeTrace_bounds r hx).2.2.2.trans (by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith)⟩
  · exact GPSArc.capArc_coord1_upper (leftY_bounds r).1 (rightY_bounds r).1
      ((leftY_bounds r).2.trans (by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith)) ((rightY_bounds r).2.trans (by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith)) hx

theorem cappedCurve_bounds_bottom (_hs : 0 < s) {x : DPlane} (hx : x∈cappedCurve r (-(4*(s:ℝ)))) :
    -(4*(s:ℝ)) ≤ x 1 ∧ x 1 ≤ 3*s := by
  rcases hx with hx|hx
  · exact ⟨(by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith : -(4*(s:ℝ)) ≤ -(3*(s:ℝ))).trans (nativeTrace_bounds r hx).2.2.1,(nativeTrace_bounds r hx).2.2.2⟩
  · exact GPSArc.capArc_coord1_lower (leftY_bounds r).2 (rightY_bounds r).2
      ((by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith : -(4*(s:ℝ)) ≤ -(3*(s:ℝ))).trans (leftY_bounds r).1)
      ((by have hn : (0:ℝ) ≤ s := Nat.cast_nonneg s; linarith : -(4*(s:ℝ)) ≤ -(3*(s:ℝ))).trans (rightY_bounds r).1) hx

#print axioms cappedCurve_separating
end KiwiLean.R404.Triangular.SchoenfliesGraph
end
