import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.RSWCorner
import KiwiLean.R404.TriangularCylinderCalculus
import KiwiLean.R404.Dec23StripWindowCore
/-! Genuine finite-size criterion, geometric core. No RSW or continuum input. -/
noncomputable section
open Real Set Filter Relation Function MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.Nolin
open KiwiLean.R398.Arm

def easyCross (p:Icc (0:ℝ) 1) (n:ℕ) : ℝ := (siteLaw p).real (horizontalRect 0 0 n (2*n))

theorem horizontal_translate_le (p:Icc (0:ℝ) 1) (x₀ y₀ x y:ℤ)(w h:ℕ) :
    (siteLaw p).real (horizontalRect x₀ y₀ w h) ≤ (siteLaw p).real (horizontalRect x y w h) := by
  let d:Site:=(x-x₀,y-y₀)
  have incl:shiftConfig d ⁻¹' horizontalRect x₀ y₀ w h ⊆ horizontalRect x y w h := by
    rintro ω ⟨l,r,hl,hr,q⟩
    refine ⟨d+l,d+r,?_,?_,q.add_left d ?_⟩
    · change x-x₀+l.1=x
      omega
    · change x-x₀+r.1=x+(w:ℤ)
      omega
    · intro z hz
      have ha:x₀≤z.1:=hz.2.1.1
      have hb:z.1≤x₀+(w:ℤ):=hz.2.1.2
      have hc:y₀≤z.2:=hz.2.2.1
      have hd:z.2≤y₀+(h:ℤ):=hz.2.2.2
      refine ⟨hz.1,?_⟩
      change (x≤x-x₀+z.1 ∧ x-x₀+z.1≤x+(w:ℤ)) ∧ (y≤y-y₀+z.2 ∧ y-y₀+z.2≤y+(h:ℤ))
      omega
  exact ((measurePreserving_shiftConfig p d).measureReal_preimage
    ((local_horizontalRect x₀ y₀ w h).measurableSet (axisRectangle_finite x₀ y₀ w h)).nullMeasurableSet).symm.le.trans
      (measureReal_mono incl (measure_ne_top _ _))

private theorem square_vertical_le_easy (p:Icc (0:ℝ) 1) (x y:ℤ){n:ℕ}(hn:0<n):
    (siteLaw p).real (verticalRect x y n n) ≤ easyCross p n := by
  let A:=horizontalRect y x n n
  have m:MeasurableSet A:=(local_horizontalRect _ _ _ _).measurableSet (axisRectangle_finite _ _ _ _)
  have incl:verticalRect x y n n ⊆ orientConfig true false ⁻¹' A := by
    rintro ω ⟨b,t,hb,ht,q⟩
    refine ⟨orientSite true false b,orientSite true false t,hb,ht,q.orient_of_mapsTo true false ?_⟩
    intro z hz
    refine ⟨?_,hz.2.2,hz.2.1⟩
    change ω (orientSite true false (orientSite true false z))=true
    rw [orientSite_involutive]
    exact hz.1
  apply (measureReal_mono (μ:=siteLaw p) incl (measure_ne_top _ _)).trans
  rw [(measurePreserving_orientConfig true false p).measureReal_preimage m.nullMeasurableSet]
  exact (horizontal_translate_le p y x 0 0 n n).trans (measureReal_mono
    (RectPivotal.crop_horizontal hn le_rfl (by omega : n≤2*n)) (measure_ne_top _ _))

/-- A component traversing a tall slab either stays in one of the
overlapping two smaller slabs, or crosses their shared square vertically. -/
theorem crossing_tall_subset (x y:ℤ){h n:ℕ}(hn:0<n) :
    horizontalRect x y n (h+n) ⊆
      horizontalRect x y n (2*n) ∪ (verticalRect x (y+n) n n ∪ horizontalRect x (y+n) n h) := by
  rintro ω ⟨l,r,hl,hr,q⟩
  let U:=openSites ω ∩ axisRectangle x y n (h+n)
  have walk:Walk U l r:=q
  have confined:Walk (U∩{z|Walk U l z}) l r:=walk.restrict_of_component (fun _ hz=>hz)
  by_cases hi:∃z:Site,Walk U l z ∧ y+2*(n:ℤ)<z.2
  · obtain ⟨z,hz,hhi⟩:=hi
    by_cases low:∃a:Site,Walk U l a ∧ a.2≤y+(n:ℤ)
    · obtain ⟨a,ha,hlow⟩:=low
      obtain ⟨d,t,hd,ht,v⟩:=((walk_reverse ha).trans hz).crosses_row_slab
        (by omega : y+(n:ℤ)<y+(n:ℤ)+n) hlow (by omega : y+(n:ℤ)+n≤z.2)
      right;left
      refine ⟨d,t,hd,ht,?_⟩
      apply v.mono
      intro z k
      exact ⟨k.1.1,k.1.2.1,k.2⟩
    · right;right
      refine ⟨l,r,hl,hr,confined.mono ?_⟩
      intro a k
      have high:¬a.2≤y+(n:ℤ):=fun hlow=>low ⟨a,k.2,hlow⟩
      have top:a.2≤y+((h+n:ℕ):ℤ):=k.1.2.2.2
      exact ⟨k.1.1,k.1.2.1,by change y+(n:ℤ)≤a.2 ∧ a.2≤y+(n:ℤ)+h;omega⟩
  · left
    refine ⟨l,r,hl,hr,confined.mono ?_⟩
    intro z k
    have bound:¬y+2*(n:ℤ)<z.2:=fun hc=>hi ⟨z,k.2,hc⟩
    exact ⟨k.1.1,k.1.2.1,k.1.2.2.1,by change z.2≤y+((2*n:ℕ):ℤ);omega⟩

theorem tall_crossing_bound (p:Icc (0:ℝ) 1){n:ℕ}(hn:0<n)(j:ℕ)(x y:ℤ):
    (siteLaw p).real (horizontalRect x y n ((2+j)*n)) ≤ (2*(j:ℝ)+1)*easyCross p n := by
  induction j generalizing x y with
  | zero => simpa only [Nat.add_zero,Nat.cast_zero,mul_zero,zero_add,one_mul,easyCross] using horizontal_translate_le p x y 0 0 n (2*n)
  | succ j ih =>
    let h:ℕ:=(2+j)*n
    have repl:(2+j.succ)*n=h+n:=by dsimp [h];ring
    have concl:=(measureReal_mono (μ:=siteLaw p) (crossing_tall_subset (h:=h) x y hn) (measure_ne_top _ _)).trans
       ((measureReal_union_le _ _).trans (add_le_add (le_refl _) (measureReal_union_le _ _)))
    rw [repl,Nat.cast_succ]
    have a:(siteLaw p).real (horizontalRect x y n (2*n))≤easyCross p n:=horizontal_translate_le p x y 0 0 _ _
    have b:=square_vertical_le_easy p x (y+n) hn
    have c:=(ih x (y+n))
    change (siteLaw p).real (horizontalRect x (y+n) n h)≤_ at c
    linarith only [concl,a,b,c]

private theorem read_horizontal (x y:ℤ)(w h:ℕ):
    EventReads (axisRectangle_finite x y w h).toFinset (horizontalRect x y w h) := by
  intro ω ν he
  apply propext
  apply local_horizontalRect
  intro z hz
  exact he ((axisRectangle_finite x y w h).mem_toFinset.mpr hz)

/-- Two disjoint full-height slices in a horizontal path; the one-column
separation is essential for their exact site-law independence. -/
theorem easy_cross_square (p:Icc (0:ℝ) 1){n m:ℕ}(hn:0<n)(room:2*n+1≤m)(ht:2*m≤6*n):
    easyCross p m ≤ 81*(easyCross p n)^2 := by
  let d:ℤ:=(n:ℤ)+1
  let A:=horizontalRect 0 0 n (2*m)
  let B:=horizontalRect d 0 n (2*m)
  have pick (x:ℤ)(lo:0≤x)(up:x+(n:ℤ)≤m):horizontalRect 0 0 m (2*m) ⊆ horizontalRect x 0 n (2*m) := by
    rintro ω ⟨l,r,hl,hr,q⟩
    obtain ⟨a,b,ha,hb,v⟩:=q.crosses_coordinate_slab (by omega : x<x+(n:ℤ)) (by omega : l.1≤x) (by omega : x+(n:ℤ)≤r.1)
    refine ⟨a,b,ha,hb,?_⟩
    apply v.mono
    intro z h
    exact ⟨h.1.1,h.2,h.1.2.2⟩
  have sub:horizontalRect 0 0 m (2*m)⊆A∩B:=fun _ h=>⟨pick 0 (by omega) (by omega) h,pick d (by dsimp[d];omega) (by dsimp[d];omega) h⟩
  have off:Disjoint (axisRectangle_finite 0 0 n (2*m)).toFinset (axisRectangle_finite d 0 n (2*m)).toFinset:=by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have a: z.1≤0+(n:ℤ) := ((axisRectangle_finite 0 0 n (2*m)).mem_toFinset.mp ha).1.2
    have b: d≤z.1 := ((axisRectangle_finite d 0 n (2*m)).mem_toFinset.mp hb).1.1
    dsimp[d] at b
    omega
  have est (x:ℤ):(siteLaw p).real (horizontalRect x 0 n (2*m))≤9*easyCross p n:=
    (measureReal_mono (μ:=siteLaw p) (RectPivotal.crop_horizontal hn le_rfl ht) (measure_ne_top _ _)).trans (by
      convert tall_crossing_bound p hn 4 x 0 using 1 ; norm_num)
  apply (measureReal_mono (μ:=siteLaw p) sub (measure_ne_top _ _)).trans
  rw [siteLaw_multiply_of_disjoint_events p off (read_horizontal _ _ _ _) (read_horizontal _ _ _ _)]
  have nonneg:0≤9*easyCross p n:=mul_nonneg (by norm_num) measureReal_nonneg
  have v:=mul_le_mul (est 0) (est d) measureReal_nonneg nonneg
  change _ ≤ 81*easyCross p n^2
  linarith only [v]

#print axioms crossing_tall_subset
#print axioms tall_crossing_bound
#print axioms easy_cross_square
end KiwiLean.R404.Triangular.Nolin