import KiwiLean.R404.Dec24NolinBlockCrossing
import KiwiLean.R404.TriangularSiteLawMonotone
import KiwiLean.R398.HexSquareHalf

/-! Relate Nolin's uncoloured end sides to the exact coloured finite
Hex board. This includes the one-site inner board and arbitrary bias. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory KiwiLean.R398.Arm

theorem core_padded (x y:ℤ)(w h:ℕ):
    core (x-1) (y-1) (w+2) (h+2) = horizontalRect x y w h:=by
  have box:strictBox (x-1) (y-1) (w+2) (h+2)=axisRectangle x y w h:=by
    ext z
    change (x-1<z.1 ∧ z.1<x-1+((w+2:ℕ):ℤ) ∧ y-1<z.2 ∧ z.2<y-1+((h+2:ℕ):ℤ)) ↔
      (x≤z.1 ∧ z.1≤x+(w:ℤ)) ∧ y≤z.2 ∧ z.2≤y+(h:ℤ)
    push_cast;omega
  unfold core horizontalRect
  rw [box]
  ext ω;constructor
  · rintro ⟨a,b,ha,hb,P⟩;exact ⟨a,b,by omega,by push_cast at hb;omega,P⟩
  · rintro ⟨a,b,ha,hb,P⟩;exact ⟨a,b,by omega,by push_cast;omega,P⟩

theorem measurable_core (x y:ℤ)(w h:ℕ):MeasurableSet (core x y w h):=by
  have loc:KiwiLean.R398.Arm.SiteLocal (strictBox x y w h) (core x y w h):=fun {_ _} a=>local_core x y w h _ _ a
  exact loc.measurableSet (finite_strict ..)

theorem monotone_core {p q:Set.Icc (0:ℝ) 1}(pq:p≤q)(x y:ℤ)(w h:ℕ):
    (siteLaw p).real (core x y w h) ≤ (siteLaw q).real (core x y w h):=by
  apply siteLaw_real_mono_of_increasing pq (measurable_core ..)
  rintro ω ν ⟨a,b,ha,hb,P⟩ col
  refine ⟨a,b,ha,hb,P.mono ?_⟩
  rintro z ⟨cl,hz⟩
  exact ⟨col z cl,hz⟩

theorem core_lower_translate (p:Set.Icc (0:ℝ) 1)(x y:ℤ)(w h:ℕ):
    (siteLaw p).real (core 0 0 w h)≤(siteLaw p).real (core x y w h):=by
  let d:Site:=(x,y)
  have incl:shiftConfig d ⁻¹' core 0 0 w h ⊆ core x y w h:=by
    rintro ω ⟨a,b,ha,hb,P⟩
    refine ⟨d+a,d+b,?_,?_,P.add_left d ?_⟩
    · change x+a.1=x+1;omega
    · change x+b.1=x+(w:ℤ)-1;omega
    · rintro z ⟨cl,xl,xu,yl,yu⟩
      change 0<z.1 at xl
      change z.1<0+(w:ℤ) at xu
      change 0<z.2 at yl
      change z.2<0+(h:ℤ) at yu
      exact ⟨cl,by change x<x+z.1;omega,by change x+z.1<x+(w:ℤ);omega,
        by change y<y+z.2;omega,by change y+z.2<y+(h:ℤ);omega⟩
  exact ((measurePreserving_shiftConfig p d).measureReal_preimage
    (measurable_core 0 0 w h).nullMeasurableSet).symm.le.trans (measureReal_mono incl)

theorem critical_square {m:ℕ}(mp:2≤m):
    1/2≤(siteLaw critical).real (core 0 0 m m):=by
  by_cases eq:m=2
  · subst m
    have incl:{ω:Config|ω (1,1)=true}⊆core 0 0 2 2:=by
      intro ω col
      refine ⟨(1,1),(1,1),by norm_num,by norm_num,Walk.refl ⟨col,?_⟩⟩
      norm_num [strictBox]
    have h:=(measureReal_mono (μ:=siteLaw critical) incl)
    rw [open_site_mass] at h
    exact h
  · let d:=m-2
    have dg:0<d:=by dsimp [d];omega
    have dm:d+2=m:=by dsimp [d];omega
    have A:=core_padded 1 1 d d
    norm_num only [sub_self] at A
    rw [←dm,A]
    exact (KiwiLean.R398.Arm.critical_square_crossing_half dg).symm.le.trans
      (RectPivotal.move_horizontal critical 1 1 d d)

#print axioms core_padded
#print axioms critical_square
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
end
