import KiwiLean.R404.Dec24NolinRectangleTrim
import KiwiLean.R404.TriangularSupercriticalCrossing
import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.Dec23ReflectedCircuits
/-! Map the actual open 6:1 rectangle and closed 16:1 rectangle into
the SAME ordinary 20:1 relaxed-endpoint crossing. No near-critical
asymptotics or unspecified constants appear in the event inclusions. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory

private theorem left_edge (a:Site):adjacent (a.1-1,a.2) a := by
  apply Or.inl
  change |a.1-(a.1-1)|=1 ∧ a.2=a.2
  simp
private theorem right_edge (a:Site):adjacent a (a.1+1,a.2) := by
  apply Or.inl
  change |a.1+1-a.1|=1 ∧ a.2=a.2
  simp
private theorem widen {s:ℕ}{x y:Site}{ω:Config} (left:x.1=(s:ℤ))(right:y.1=2*(s:ℤ))
    (W:Walk (openSites ω∩wideClosedRectangle s) x y):
    ω∈relaxedHorizontal ((s:ℤ)-1) (-8*(s:ℤ)-1) (s+2) (20*(s+2)) := by
  let l:Site:=(x.1-1,x.2);let r:Site:=(y.1+1,y.2)
  have ys (a:Site)(ha:a∈wideClosedRectangle s): -8*(s:ℤ)-1≤a.2 ∧ a.2≤ -8*(s:ℤ)-1+((20*(s+2):ℕ):ℤ) := by
    obtain ⟨hl,hu⟩:=ha.2
    change -(8*(s:ℤ))≤a.2 at hl
    change a.2≤8*(s:ℤ) at hu
    push_cast;omega
  refine ⟨l,r,?_,?_,ys x W.1.2,ys y W.target_mem.2,Or.inr ⟨x,y,left_edge x,right_edge y,W.mono ?_⟩⟩
  · exact congrArg (·-1) left
  · change y.1+1=_
    push_cast;omega
  rintro a ⟨col,hx,hy⟩
  change (s:ℤ)≤a.1 ∧ a.1≤2*(s:ℤ) at hx
  change -(8*(s:ℤ))≤a.2 ∧ a.2≤8*(s:ℤ) at hy
  refine ⟨col,?_⟩
  unfold strictBox
  simp only [mem_ofPred_eq, Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul]
  omega

theorem subcritical_in_relaxed (s:ℕ):openHorizontalCrossing s ⊆
    relaxedHorizontal ((s:ℤ)-1) (-8*(s:ℤ)-1) (s+2) (20*(s+2)) := by
  rintro ω ⟨r,col⟩
  apply widen r.left r.right
  apply Walk.of_path r.path r.edge
  intro i
  have ha:=r.inside i
  refine ⟨col ⟨i,rfl⟩,ha.1,?_⟩
  have H:=ha.2
  change -(3*(s:ℤ))≤_ ∧ _≤3*(s:ℤ) at H
  change -(8*(s:ℤ))≤_ ∧ _≤8*(s:ℤ)
  omega

theorem supercritical_in_reflected (s:ℕ):wideClosedCrossing s ⊆
    KiwiLean.R398.flipColors ⁻¹' relaxedHorizontal ((s:ℤ)-1) (-8*(s:ℤ)-1) (s+2) (20*(s+2)) := by
  rintro ω ⟨x,y,left,right,path⟩
  apply widen left right
  apply path.mono
  rintro a ⟨col,inBox⟩
  change ω a=false at col
  exact ⟨by change (!ω a)=true;rw [col];rfl,inBox⟩

private theorem relaxed_shift {x y:ℤ}{w h:ℕ}:
    relaxedHorizontal x y w h ⊆ shiftConfig (x,y) ⁻¹' relaxedHorizontal 0 0 w h := by
  let z:Site:=(x,y)
  rintro ω ⟨l,r,lx,rx,ly,ry,edge⟩
  refine ⟨-z+l,-z+r,?_,?_,?_,?_,?_⟩
  · change -x+l.1=0;omega
  · change -x+r.1=0+(w:ℤ);omega
  · change 0≤ -y+l.2 ∧ -y+l.2≤0+(h:ℤ)
    change y≤l.2 ∧ l.2≤y+(h:ℤ) at ly
    omega
  · change 0≤ -y+r.2 ∧ -y+r.2≤0+(h:ℤ)
    change y≤r.2 ∧ r.2≤y+(h:ℤ) at ry
    omega
  · rcases edge with edge|⟨a,b,la,br,path⟩
    · exact Or.inl ((adjacent_add_left_iff _ _ _).mpr edge)
    refine Or.inr ⟨-z+a,-z+b,(adjacent_add_left_iff _ _ _).mpr la,(adjacent_add_left_iff _ _ _).mpr br,
       path.add_left (-z) ?_⟩
    rintro u ⟨color,ux,vx,uy,vy⟩
    constructor
    · change ω (z+(-z+u))=true
      rw [add_neg_cancel_left];exact color
    · change 0< -x+u.1 ∧ -x+u.1<0+(w:ℤ) ∧ 0< -y+u.2 ∧ -y+u.2<0+(h:ℤ)
      omega

private theorem probability_preimage_le {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ:Measure X}{ν:Measure Y}[IsFiniteMeasure ν]{f:X→Y}(H:MeasurePreserving f μ ν)(E:Set Y):
    μ.real (f ⁻¹' E)≤ν.real E:=by
  apply ENNReal.toReal_mono (measure_ne_top ν E)
  have raw:=Measure.le_map_apply (μ:=μ) H.measurable.aemeasurable E
  rwa [H.map_eq] at raw

theorem paired_padded_bounds (p:Set.Icc (0:ℝ) 1)(s:ℕ):
    (siteLaw p).real (openHorizontalCrossing s) ≤ (siteLaw p).real (relaxedHorizontal 0 0 (s+2) (20*(s+2))) ∧
    (siteLaw p).real (wideClosedCrossing s) ≤ (siteLaw (unitInterval.symm p)).real (relaxedHorizontal 0 0 (s+2) (20*(s+2))) := by
  have translated (b:Set.Icc (0:ℝ) 1):
      (siteLaw b).real (relaxedHorizontal ((s:ℤ)-1) (-8*(s:ℤ)-1) (s+2) (20*(s+2)))≤
        (siteLaw b).real (relaxedHorizontal 0 0 (s+2) (20*(s+2))) :=
    (measureReal_mono relaxed_shift).trans (probability_preimage_le (measurePreserving_shiftConfig b _) _)
  exact ⟨(measureReal_mono (subcritical_in_relaxed s)).trans (translated p),
    (measureReal_mono (supercritical_in_reflected s)).trans ((probability_preimage_le (Pivotal.measurePreserving_flipColors p) _).trans (translated _))⟩
#print axioms paired_padded_bounds
end KiwiLean.R404.Triangular.OrdinaryArms
