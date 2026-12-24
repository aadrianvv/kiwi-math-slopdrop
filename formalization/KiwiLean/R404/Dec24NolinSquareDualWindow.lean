import KiwiLean.R404.Dec24NolinPhysicalSquares
import KiwiLean.R404.Dec23ReflectedCircuits
import KiwiLean.R404.Dec24PureRectangleNative

/-! Exact colour reversal for the uncoloured-endpoint finite Nolin
events. The 2x2 square has just one inner site and is handled literally;
no finite critical-box convention is hidden in the RSW translation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory KiwiLean.R398.Arm

def reverseAxes (ω:Config):Config:=orientConfig true false (KiwiLean.R398.flipColors ω)

theorem reverseAxes_preserves (p:Set.Icc (0:ℝ) 1):
    MeasurePreserving reverseAxes (siteLaw p) (siteLaw (unitInterval.symm p)) :=
  (measurePreserving_orientConfig true false (unitInterval.symm p)).comp (Pivotal.measurePreserving_flipColors p)

private theorem transpose_board {ω:Config}{m:ℕ}(H:KiwiLean.R398.flipColors ω∈verticalRect 0 0 m m) :
    reverseAxes ω∈horizontalRect 0 0 m m:=by
  obtain ⟨a,b,ha,hb,P⟩:=H
  refine ⟨orientSite true false a,orientSite true false b,ha,hb,P.orient_of_mapsTo true false ?_⟩
  rintro z ⟨color,hx,hy⟩
  refine ⟨?_,hy,hx⟩
  change (!ω (orientSite true false (orientSite true false z)))=true
  rw [orientSite_involutive true false z];exact color

private theorem one_site (p:Set.Icc (0:ℝ) 1):(siteLaw p).real (core 0 0 2 2)=(p:ℝ):=by
  have E:core 0 0 2 2={ω:Config|ω (1,1)=true}:=by
    ext ω;constructor
    · rintro ⟨a,b,ha,_,Q⟩
      have hy:=Q.1.2.2.2
      have e:a=(1,1):=by
        apply Prod.ext
        · change a.1=1;omega
        · change a.2=1;change 0<a.2 ∧ a.2<0+(2:ℕ) at hy;omega
      exact e ▸ Q.1.1
    · intro col
      refine ⟨(1,1),(1,1),by norm_num,by norm_num,Walk.refl ⟨col,?_⟩⟩
      norm_num [strictBox]
  rw [E,open_site_mass]

theorem square_reverse (p:Set.Icc (0:ℝ) 1){n:ℕ}(np:2≤n):
    1-(siteLaw p).real (core 0 0 n n)≤(siteLaw (unitInterval.symm p)).real (core 0 0 n n):=by
  by_cases eq:n=2
  · subst n;rw [one_site,one_site];rfl
  let m:=n-2
  have mp:0<m:=by dsimp [m];omega
  have mn:m+2=n:=by dsimp [m];omega
  let A:=horizontalRect 0 0 m m
  have cover:A∪reverseAxes ⁻¹' A=univ:=Set.eq_univ_of_forall (fun ω=>
    (hex_square_crossing_dichotomy m mp ω).imp_right transpose_board)
  have both:=measureReal_union_le (μ:=siteLaw p) A (reverseAxes ⁻¹' A)
  rw [cover,probReal_univ,(reverseAxes_preserves p).measureReal_preimage
    ((local_horizontalRect 0 0 m m).measurableSet (axisRectangle_finite 0 0 m m)).nullMeasurableSet] at both
  have le (b:Set.Icc (0:ℝ) 1):(siteLaw b).real A≤(siteLaw b).real (core 0 0 n n):=by
    have H:=core_padded 1 1 m m
    norm_num only [sub_self] at H
    rw [←mn,H]
    exact RectPivotal.move_horizontal b 1 1 m m
  linarith only [both,le p,le (unitInterval.symm p)]

private theorem disjoint_rectangle {n h:ℕ}(np:2≤n)(hp:3≤h):
    Disjoint (core 0 0 n h) (reverseAxes ⁻¹' core 0 0 h n):=by
  apply Set.disjoint_left.mpr
  rintro ω ⟨a,b,ha,hb,P⟩ ⟨l,r,hl,hr,Q⟩
  let X:=orientSite true false l
  let Y:=orientSite true false r
  let recB:=latticeAxisRectangle 1 ((n:ℤ)-1) 1 ((h:ℤ)-1)
  have Q':Walk (closedSites ω∩recB) X Y:=by
    apply Q.orient_of_mapsTo true false
    rintro z ⟨col,xl,xu,yl,yu⟩
    refine ⟨?_,?_⟩
    · change ω (orientSite true false z)=false
      change (!ω (orientSite true false z))=true at col
      cases v:ω (orientSite true false z)<;>simp_all
    · change 1≤z.2 ∧ z.2≤(n:ℤ)-1 ∧ 1≤z.1 ∧ z.1≤(h:ℤ)-1
      omega
  have P':Walk (openSites ω∩recB) a b:=P.mono (by
    rintro z ⟨col,xl,xu,yl,yu⟩;refine ⟨col,?_⟩
    change 1≤z.1 ∧ z.1≤(n:ℤ)-1 ∧ 1≤z.2 ∧ z.2≤(h:ℤ)-1;omega)
  have xh:X.2=1:=by change l.1=1;omega
  have yh:Y.2=(h:ℤ)-1:=by change r.1=(h:ℤ)-1;omega
  by_cases e:n=2
  · have ay:=P'.1.2.2.2
    have q:=Q'.cross_coord_strip Prod.snd (fun {_ _} edge=>adjacent_second_le_add_one edge)
      (a:=a.2) (b:=a.2) le_rfl (by omega) (by omega)
    obtain ⟨z,_,zy,_,W⟩:=q
    have zx:=W.1.1.2.1;have zx':=W.1.1.2.2.1
    have za:z=a:=by
      apply Prod.ext
      · change 1≤z.1 at zx;change z.1≤(n:ℤ)-1 at zx';omega
      · exact zy
    have C:=W.1.1.1
    change ω z=false at C
    have O:=P.1.1
    change ω a=true at O
    rw [za,O] at C;contradiction
  · obtain ⟨z,O,C⟩:=latticeRectangleCrossingsIntersect_pure 1 ((n:ℤ)-1) 1 ((h:ℤ)-1)
      (openSites ω) (closedSites ω) a b X Y (by omega) (by omega) (by omega) (by omega) xh yh P' Q'
    have ho:=O.target_mem.1;have hc:=C.target_mem.1
    change ω z=true at ho;change ω z=false at hc
    rw [ho] at hc;contradiction

theorem crossing_reverse (p:Set.Icc (0:ℝ) 1){n h:ℕ}(np:2≤n)(hp:3≤h):
    (siteLaw p).real (core 0 0 n h)≤1-(siteLaw (unitInterval.symm p)).real (core 0 0 h n):=by
  let rev:=reverseAxes_preserves p
  have B:=measurable_core 0 0 h n
  have raw:=measureReal_union (μ:=siteLaw p) (disjoint_rectangle np hp) (rev.measurable B)
  rw [rev.measureReal_preimage B.nullMeasurableSet] at raw
  have one:(siteLaw p).real (core 0 0 n h ∪ reverseAxes ⁻¹' core 0 0 h n)≤1:=measureReal_le_one
  linarith only [one,raw]

#print axioms square_reverse
#print axioms crossing_reverse
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end


