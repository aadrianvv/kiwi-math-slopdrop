import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.TriangularRepresentativeExistence
import KiwiLean.R404.TriangularSupercriticalCrossing
/-! Transmit a failure probability of a single origin 4-by-1
majority-color crossing to the fixed, wider *minority*-color tests.
The proof stitches five 4-by-1s and four transverse overlaps.
No RSW, FKG, decorrelation, or shape-comparison input is needed here. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm Pivotal

private theorem moved (p:Icc (0:ℝ) 1) (x y:ℤ)(w h:ℕ):
    (siteLaw p).real (horizontalRect x y w h)ᶜ ≤ (siteLaw p).real (horizontalRect 0 0 w h)ᶜ := by
  let A:=horizontalRect 0 0 w h
  have m:MeasurableSet A:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have incl:shiftConfig (x,y) ⁻¹' A ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,path⟩
    refine ⟨(x,y)+l,(x,y)+r,?_,?_,path.add_left (x,y) ?_⟩
    · change x+l.1=x
      omega
    · change x+r.1=x+(w:ℤ)
      omega
    intro z hz
    obtain ⟨⟨hx1,hx2⟩,⟨hy1,hy2⟩⟩:=hz.2
    change 0 ≤ z.1 at hx1
    change z.1 ≤ 0+(w:ℤ) at hx2
    change 0 ≤ z.2 at hy1
    change z.2 ≤ 0+(h:ℤ) at hy2
    refine ⟨hz.1,?_⟩
    change (x≤x+z.1 ∧ x+z.1≤x+(w:ℤ)) ∧ (y≤y+z.2 ∧ y+z.2≤y+(h:ℤ))
    omega
  exact (measureReal_mono (μ:=siteLaw p) (compl_subset_compl.mpr incl) (measure_ne_top _ _)).trans
    ((measurePreserving_shiftConfig p (x,y)).measureReal_preimage m.compl.nullMeasurableSet).le

private theorem transposed (p:Icc (0:ℝ) 1) (x y:ℤ)(w h:ℕ):
    (siteLaw p).real (verticalRect x y w h)ᶜ ≤ (siteLaw p).real (horizontalRect y x h w)ᶜ := by
  let A:=horizontalRect y x h w
  have m:MeasurableSet A:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have incl:orientConfig true false ⁻¹' A ⊆ verticalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,path⟩
    exact ⟨orientSite true false l,orientSite true false r,hl,hr,
      path.orient_of_mapsTo true false (fun _ z=>⟨z.1,z.2.2,z.2.1⟩)⟩
  exact (measureReal_mono (μ:=siteLaw p) (compl_subset_compl.mpr incl) (measure_ne_top _ _)).trans
    ((measurePreserving_orientConfig true false p).measureReal_preimage m.compl.nullMeasurableSet).le

private theorem shortened {n:ℕ} (hn:0<n):
    horizontalRect 0 0 (4*n) n ⊆ horizontalRect 0 0 n n := by
  rintro ω ⟨l,r,hl,hr,path⟩
  obtain ⟨a,b,ha,hb,z⟩:=path.crosses_coordinate_slab (by exact_mod_cast hn : (0:ℤ) < n) hl.le
    (by omega : (n:ℤ) ≤ r.1)
  refine ⟨a,b,ha,by simpa only [zero_add] using hb,z.mono ?_⟩
  intro q h
  refine ⟨h.1.1,?_,h.1.2.2⟩
  change 0 ≤ q.1 ∧ q.1 ≤ 0+(n:ℤ)
  simpa only [Set.mem_ofPred_eq,zero_add] using h.2

private theorem three_failures {μ:Measure Config} [IsFiniteMeasure μ] {A B C D:Set Config}
    (incl:A∩(B∩C) ⊆ D):
    μ.real Dᶜ ≤ μ.real Aᶜ+(μ.real Bᶜ+μ.real Cᶜ) := by
  have contra:Dᶜ ⊆ Aᶜ∪(Bᶜ∪Cᶜ):=by
    intro x h
    by_cases ha:x∈A
    · by_cases hb:x∈B
      · exact Or.inr (Or.inr fun hc=>h (incl ⟨ha,hb,hc⟩))
      exact Or.inr (Or.inl hb)
    exact Or.inl ha
  exact (measureReal_mono contra (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
     (add_le_add (le_refl _) (measureReal_union_le _ _)))

private theorem many_strips (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n)(j:ℕ)(x y:ℤ):
    (siteLaw p).real (horizontalRect x y ((4+3*j)*n) n)ᶜ ≤
      (2*(j:ℝ)+1)*(siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ := by
  set U:ℝ:=(siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ
  induction j with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero,Nat.cast_zero,mul_zero,zero_add,one_mul] using moved p x y (4*n) n
  | succ j ih =>
    let w:ℕ:=(4+3*j)*n
    let d:=x+((w-n:ℕ):ℤ)
    have hw:n≤w:=by dsimp [w];nlinarith only [Nat.zero_le (3*j*n)]
    have hv:n≤4*n:=by omega
    have H:(horizontalRect x y w n) ∩ (horizontalRect d y (4*n) n ∩ verticalRect d y n n)
        ⊆ horizontalRect x y (w+(4*n-n)) n := by
      intro ω h
      exact horizontalRect_glue hn hw hv h.1 h.2.1 h.2.2
    have vert:(siteLaw p).real (verticalRect d y n n)ᶜ ≤ U:=
      (transposed p d y n n).trans ((moved p y d n n).trans
        (measureReal_mono (compl_subset_compl.mpr (shortened hn)) (measure_ne_top _ _)))
    have hh:w+(4*n-n)=(4+3*(j+1))*n := by dsimp [w];rw [show 4*n-n=3*n by omega];ring
    rw [←hh,Nat.cast_succ]
    have estimate:=((three_failures (μ:=siteLaw p) H).trans
      (add_le_add ih (add_le_add (moved p d y (4*n) n) vert)))
    change _ ≤ (2*((j:ℝ)+1)+1)*U
    convert estimate using 1 ; ring

/-- An open path in the narrow literal strip is also a horizontal
crossing of the sixteen-to-one containing strip. -/
private def easy (n:ℕ):Set Config:=horizontalRect (n:ℤ) (-8*(n:ℤ)) n (16*n)
private def long (n:ℕ):Set Config:=verticalRect (n:ℤ) (-8*(n:ℤ)) n (16*n)

private theorem open_test_subset {n:ℕ}:openHorizontalCrossing n ⊆ easy n := by
  rintro ω ⟨r,opened⟩
  obtain w:=r.vertices_connected (mem_range_self 0) (mem_range_self (Fin.last (r.length+1)))
  refine ⟨_,_,r.left,by rw [r.right];ring,w.mono ?_⟩
  rintro z h
  obtain ⟨i,rfl⟩:=h
  have box:=r.inside i
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=box
  change _ ≤ (r.path i).1 at h1
  change (r.path i).1 ≤ 2*(n:ℤ) at h2
  change -(3*(n:ℤ)) ≤ (r.path i).2 at h3
  change (r.path i).2 ≤ 3*(n:ℤ) at h4
  refine ⟨opened (mem_range_self i),?_⟩
  change ((n:ℤ) ≤ (r.path i).1 ∧ (r.path i).1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤(r.path i).2 ∧ (r.path i).2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

private theorem closed_test_subset {n:ℕ}:wideClosedCrossing n ⊆ R398.flipColors ⁻¹' easy n := by
  rintro ω ⟨l,r,hl,hr,w⟩
  refine ⟨_,_,hl,by rw [hr];ring,w.mono ?_⟩
  intro z hz
  obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hz.2
  change _ ≤ z.1 at h1
  change z.1 ≤ 2*(n:ℤ) at h2
  change -(8*(n:ℤ)) ≤ z.2 at h3
  change z.2 ≤ 8*(n:ℤ) at h4
  refine ⟨by change (!ω z)=true;rw [show ω z=false from hz.1];rfl,?_⟩
  change ((n:ℤ) ≤ z.1 ∧ z.1 ≤ (n:ℤ)+n) ∧ (-8*(n:ℤ)≤z.2 ∧ z.2 ≤ -8*(n:ℤ)+(16*n:ℕ))
  push_cast
  omega

private theorem blocked {n:ℕ}(hn:0<n): R398.flipColors ⁻¹' easy n ⊆ (long n)ᶜ := by
  rintro ω ⟨l,r,hl,hr,u⟩ ⟨b,t,hb,ht,v⟩
  obtain ⟨z,zu,zv⟩:=perpendicular_walks_meet hn inter_subset_right inter_subset_right hl hr hb ht u v
  have black:ω z=true:=zv.target_mem.1
  have white:(!ω z)=true:=zu.target_mem.1
  simp [black] at white

private theorem wide_failure (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n):
    (siteLaw p).real (long n)ᶜ ≤ 9 * (siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ := by
  exact (transposed p (n:ℤ) (-8*(n:ℤ)) n (16*n)).trans (by
    convert (many_strips p hn 4 (-8*(n:ℤ)) (n:ℤ)) using 1 ; norm_num)

theorem minority_strip_failure (p:Icc (0:ℝ) 1) {n:ℕ}(hn:0<n):
    (siteLaw p).real (wideClosedCrossing n) ≤ 9*(siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ ∧
    (siteLaw (unitInterval.symm p)).real (openHorizontalCrossing n) ≤ 9*(siteLaw p).real (horizontalRect 0 0 (4*n) n)ᶜ := by
  constructor
  · exact (measureReal_mono (closed_test_subset.trans (blocked hn)) (measure_ne_top _ _)).trans (wide_failure p hn)
  have m:MeasurableSet (easy n):=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  apply (measureReal_mono open_test_subset (measure_ne_top _ _)).trans
  rw [←(measurePreserving_flipColors p).measureReal_preimage m.nullMeasurableSet]
  exact (measureReal_mono (blocked hn) (measure_ne_top _ _)).trans (wide_failure p hn)

#print axioms minority_strip_failure
end KiwiLean.R404.Triangular.Nolin