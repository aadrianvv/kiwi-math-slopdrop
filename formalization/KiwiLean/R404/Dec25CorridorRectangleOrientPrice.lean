import KiwiLean.R404.Dec25CorridorRectangleFaces
import KiwiLean.R404.Dec25CorridorFlushWallPrice

/-! Any side of a nonempty terminal rectangle inside any genuine
enclosing rectangle. Only a BUF around the *opposite* terminal is
required; the side itself is allowed to be exactly on the room wall. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore KiwiLean.R398.Arm
open scoped Classical

theorem across_pull_colour (s t:Bool)(D P B:Set Site)(u:Config)(b:Bool):
    across (D∩{z|u z=b}) P (orientSite s t ⁻¹' B) ↔
      across ((orientSite s t ⁻¹' D)∩{z|orientConfig s t u z=b}) (orientSite s t ⁻¹' P) B:=by
  constructor
  · rintro ⟨a,ma,v,mv,w⟩
    refine ⟨_,(show orientSite s t (orientSite s t a)∈P by rw [orientSite_involutive s t a]; exact ma),
      _,mv,w.orient_of_mapsTo s t ?_⟩
    intro z hz
    change orientSite s t (orientSite s t z)∈D ∧ u (orientSite s t (orientSite s t z))=b
    rw [orientSite_involutive s t z]; exact hz
  · rintro ⟨a,ma,v,mv,w⟩
    refine ⟨_,ma,_,(show orientSite s t (orientSite s t v)∈B by rw [orientSite_involutive s t v]; exact mv),
      w.orient_of_mapsTo s t (fun _ hz=>hz)⟩

theorem oriented_rectangle_budget {β:ℝ}(bp:0<β):
    ∃ M:ℕ,1≤M ∧ ∀{ε:ℝ},0<ε→∃K n:ℕ,1≤K ∧ 1≤n ∧
    ∀{r t H N:ℕ}(D B:Rect)(P:Set Site)(s v:Bool),
      B.inside D → B.xlo≤B.xhi → B.ylo≤B.yhi →
      (B.axes s v).xhi < (B.axes s v).xlo+((N*r:ℕ):ℤ) →
      n≤r → K*(r+1)<t → 20≤t+2+r → M*(t+2+r)≤H →
      (∀a∈P,∀z∈B.sites,a∉boxAround z H) →
      (siteLaw critical).real {u | ∃b:Bool,
        ¬(across (D.sites∩{z|u z=b}) P (B.sideApron s v r) ↔
          across (D.sites∩{z|u z=b}) P (B.sideRead s v))}
        ≤ (N:ℝ)*(ε*(r+1:ℕ)/t)+2*β:=by
  obtain ⟨M,mp,all⟩:=flush_side_budget bp
  refine ⟨M,mp,fun {ε} ep=>?_⟩
  obtain ⟨K,n,kp,np,side⟩:=all ep
  refine ⟨K,n,kp,np,fun {r t H N} D B P s v inside bx by' len nr big twenty scale sep=>?_⟩
  let f:=orientSite s v
  let V:=B.axes s v
  let W:=D.axes s v
  have stable:V.inside W:=Rect.axes_inside inside s v
  obtain ⟨xl,xh,yl,yh⟩:=stable
  have circle:=Rect.axes_nonempty bx by' s v
  have nx:V.xlo≤V.xhi:=circle.1
  have ny:V.ylo≤V.yhi:=circle.2
  have safe (a:Site)(ap:a∈f ⁻¹' P)(x:ℤ)(lo:V.xlo≤x)(hi:x≤V.xhi):
      a∉boxAround (x,V.yhi) H:=by
    intro h
    have mem:(x,V.yhi)∈V.sites:=⟨lo,hi,ny,le_rfl⟩
    have physical:f (x,V.yhi)∈B.sites:=by
      change (x,V.yhi)∈orientSite s v ⁻¹' B.sites
      rw [←B.axes_sites s v];exact mem
    apply sep (f a) ap _ physical
    change latticeDist (orientSite s v (x,V.yhi)) (orientSite s v a)≤H
    rwa [latticeDist_orientSite]
  have ht:t+2≤H:=(show t+2≤t+2+r by omega).trans
    ((Nat.le_mul_of_pos_left _ mp).trans scale)
  let A:=aboveStrip V.xlo V.xhi V.yhi r
  let T:=flatSide V.xlo V.xhi V.yhi
  let E:Set Config:={u|∃b:Bool,¬(across (W.sites∩{z|u z=b}) (f ⁻¹' P) A ↔
      across (W.sites∩{z|u z=b}) (f ⁻¹' P) T)}
  have bd:(siteLaw critical).real E≤(N:ℝ)*(ε*(r+1:ℕ)/t)+2*β:=by
    apply side W.sites (f ⁻¹' P) len nr big twenty scale
    · by_cases top:V.yhi+((t:ℤ)+2)≤W.yhi
      · left;intro z lo hi low high;exact ⟨xl.trans lo,hi.trans xh,yl.trans (ny.trans low),high.trans top⟩
      right;intro z hz _ _;exact hz.2.2.2.trans (by omega)
    · intro a ap x lo hi h;exact safe a ap x lo hi ((show latticeDist _ a≤t+2 from h).trans ht)
    · intro a ap;exact ⟨safe a ap _ le_rfl nx,safe a ap _ nx le_rfl⟩
  apply (le_trans _ bd)
  have incl: {u : Config|∃b:Bool,¬(across (D.sites∩{z|u z=b}) P (B.sideApron s v r) ↔
          across (D.sites∩{z|u z=b}) P (B.sideRead s v))} ⊆ orientConfig s v ⁻¹' E:=by
    rintro u ⟨b,miss⟩
    refine ⟨b,fun h=>miss ((across_pull_colour s v D.sites P A u b).trans ?_)⟩
    rw [←D.axes_sites s v]
    apply h.trans
    have ret:=(across_pull_colour s v D.sites P T u b).symm
    rwa [←D.axes_sites s v] at ret
  apply (measureReal_mono incl).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  have mp':=measurePreserving_orientConfig s v critical
  simpa only [mp'.map_eq] using Measure.le_map_apply (μ:=siteLaw critical) mp'.measurable.aemeasurable E

#print axioms across_pull_colour
#print axioms oriented_rectangle_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

