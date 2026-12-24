import KiwiLean.R398.HexSquare
import KiwiLean.R404.Dec23NolinIndependentSlabs
import KiwiLean.R404.Dec23ReflectedCircuits
/-! In the actual triangular rhombi: an easy minority crossing and the
transverse hard majority crossing are disjoint, at every p. On squares
Hex gives the exact complementary identity. This turns the high-probability
form of the ordinary RSW hard crossing theorem (Nolin Theorem 2, k=2)
into the one low-probability minority measurement (7.22). -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Set Filter Real MeasureTheory KiwiLean.R398 R398.Arm Pivotal
open scoped ENNReal Classical Topology

private def flipSwap : Config→Config:=orientConfig true false ∘ flipColors
private theorem preserve_flipSwap (p:Icc (0:ℝ) 1):
    MeasurePreserving flipSwap (siteLaw p) (siteLaw (unitInterval.symm p)):=
  (measurePreserving_orientConfig true false _).comp (measurePreserving_flipColors p)

private theorem transpose_rect {w h:ℕ} {ω:Config}:
    ω∈verticalRect 0 0 w h ↔ orientConfig true false ω∈horizontalRect 0 0 h w:=by
  constructor
  · rintro ⟨b,t,hb,ht,p⟩
    refine ⟨orientSite true false b,orientSite true false t,hb,ht,p.orient_of_mapsTo true false ?_⟩
    intro z hz
    refine ⟨?_,⟨hz.2.2,hz.2.1⟩⟩
    change ω (orientSite true false (orientSite true false z))=true
    rw [orientSite_involutive]
    exact hz.1
  · rintro ⟨l,r,hl,hr,p⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      p.orient_of_mapsTo true false (fun _ hz=>⟨hz.1,⟨hz.2.2,hz.2.1⟩⟩)⟩

private theorem disjoint_flipped_perpendicular {w h:ℕ} (wp:0<w):
    Disjoint (horizontalRect 0 0 w h) (flipSwap ⁻¹' horizontalRect 0 0 h w):=by
  apply Set.disjoint_left.mpr
  rintro ω ⟨l,r,hl,hr,p⟩ B
  obtain ⟨b,t,hb,ht,q⟩:=transpose_rect.mpr (show orientConfig true false (flipColors ω)∈horizontalRect 0 0 h w from B)
  obtain ⟨u,ux,uy⟩:=perpendicular_walks_meet wp inter_subset_right inter_subset_right hl hr hb ht p q
  have one:ω u=true:=ux.target_mem.1
  have two:(!ω u)=true:=uy.target_mem.1
  rw [one] at two
  exact Bool.false_ne_true two

theorem complementary_rectangle_inequality (p:Icc (0:ℝ) 1) {w h:ℕ} (wp:0<w):
    (siteLaw p).real (horizontalRect 0 0 w h)+(siteLaw (unitInterval.symm p)).real (horizontalRect 0 0 h w)≤1:=by
  let C:=horizontalRect 0 0 h w
  have m:MeasurableSet C:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  rw [←(preserve_flipSwap p).measureReal_preimage m.nullMeasurableSet,←measureReal_union (disjoint_flipped_perpendicular wp) ((preserve_flipSwap p).measurable m)]
  exact measureReal_le_one

theorem complementary_square_exact (p:Icc (0:ℝ) 1) {n:ℕ} (np:0<n):
    (siteLaw p).real (horizontalRect 0 0 n n)+(siteLaw (unitInterval.symm p)).real (horizontalRect 0 0 n n)=1:=by
  let S:=horizontalRect 0 0 n n
  have m:MeasurableSet S:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have covers:S∪flipSwap ⁻¹' S=univ:=by
    ext ω
    simp only [mem_union,mem_univ,iff_true]
    exact (hex_square_crossing_dichotomy n np ω).imp_right transpose_rect.mp
  rw [←(preserve_flipSwap p).measureReal_preimage m.nullMeasurableSet,←measureReal_union (disjoint_flipped_perpendicular np) ((preserve_flipSwap p).measurable m),covers,measureReal_def,measure_univ,ENNReal.toReal_one]

/-- Only the behavior f₂(t)→1 as t↑1 in the general homogeneous RSW
theorem. The probability is for a true majority *hard* rhombus. -/
def HighMajorityRSW2:Prop:=∀a:ℝ,0<a→∃ε:ℝ,0<ε ∧ ε<1/2 ∧
  ∀q:Icc (0:ℝ) 1,∀n:ℕ,0<n → 1-ε≤(siteLaw q).real (horizontalRect 0 0 n n) →
    1-a≤(siteLaw q).real (horizontalRect 0 0 (2*n) n)

theorem failed_square_controls_easy (rsw:HighMajorityRSW2) {a:ℝ} (ap:0<a):
    ∃ε:ℝ,0<ε ∧ ε<1/2 ∧ ∀p:Icc (0:ℝ) 1,∀n:ℕ,0<n→
      (siteLaw p).real (horizontalRect 0 0 n n)≤ε → easyCross p n≤a:=by
  obtain ⟨ε,ep,es,H⟩:=rsw a ap
  refine ⟨ε,ep,es,?_⟩
  intro p n np small
  have eq:=complementary_square_exact p np
  have hi:=H (unitInterval.symm p) n np (by linarith only [eq,small])
  have no:=complementary_rectangle_inequality (h:=2*n) p np
  change (siteLaw p).real (horizontalRect 0 0 n (2*n))≤a
  linarith only [hi,no]

#print axioms complementary_rectangle_inequality
#print axioms complementary_square_exact
#print axioms failed_square_controls_easy
end KiwiLean.R404.Triangular.Nolin
end
