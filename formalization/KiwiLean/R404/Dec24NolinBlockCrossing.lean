import KiwiLean.R404.Dec24NolinRectangleTrim
import KiwiLean.R404.TriangularRectangleWalkTrim
import KiwiLean.R404.Dec23ArmPriceReads

/-! The finite-size block proof of Nolin (2008), Lemma 37/Remark 38.
With Nolin's uncoloured endpoint convention the two strict inner slabs
are actually disjoint cylinders: no independence of abutting coloured
boundaries or of overlapping test rectangles is assumed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set MeasureTheory
namespace RectangleBlock

def core (x y:ℤ)(w h:ℕ):Set Config:={ω| ∃a b:Site,
    a.1=x+1 ∧ b.1=x+(w:ℤ)-1 ∧ Walk (openSites ω∩strictBox x y w h) a b}

theorem core_eq {x y:ℤ}{w h:ℕ}(wp:2≤w):core x y w h=relaxedHorizontal x y w h:=by
  ext ω;constructor
  · rintro ⟨a,b,ha,hb,P⟩
    have H:=P.1.2;have J:=P.target_mem.2
    change x<a.1 ∧ a.1<x+(w:ℤ) ∧ y<a.2 ∧ a.2<y+(h:ℤ) at H
    change x<b.1 ∧ b.1<x+(w:ℤ) ∧ y<b.2 ∧ b.2<y+(h:ℤ) at J
    refine ⟨(a.1-1,a.2),(b.1+1,b.2),by dsimp;omega,by dsimp;omega,⟨H.2.2.1.le,H.2.2.2.le⟩,
      ⟨J.2.2.1.le,J.2.2.2.le⟩,Or.inr ⟨a,b,Or.inl ⟨?_,rfl⟩,Or.inl ⟨?_,rfl⟩,P⟩⟩
    · change |a.1-(a.1-1)|=1;simp
    · change |b.1+1-b.1|=1;simp
  · rintro ⟨l,r,hl,hr,_,_,one|⟨a,b,la,br,P⟩⟩
    · have h:=adjacent_first_le one;omega
    · have a1:=adjacent_first_le la;have b1:=adjacent_first_le br
      have ha:=P.1.2.1;have hb:=P.target_mem.2.2.1
      exact ⟨a,b,by omega,by omega,P⟩

theorem finite_strict (x y:ℤ)(w h:ℕ) : (strictBox x y w h).Finite :=
  (axisRectangle_finite x y w h).subset (fun _ q=>⟨⟨q.1.le,q.2.1.le⟩,⟨q.2.2.1.le,q.2.2.2.le⟩⟩)

theorem local_core (x y:ℤ)(w h:ℕ):Pivotal.ReadsSites (strictBox x y w h) (core x y w h):=by
  have move {ω ν:Config}(H:∀z∈strictBox x y w h,ω z=ν z)
      (A:ω∈core x y w h):ν∈core x y w h:=by
    obtain ⟨a,b,ha,hb,P⟩:=A
    refine ⟨a,b,ha,hb,P.mono ?_⟩
    rintro z ⟨color,hz⟩
    exact ⟨(H z hz).symm.trans color,hz⟩
  exact fun ω ν H=>⟨move H,move (fun z hz=>(H z hz).symm)⟩

theorem core_subslab {x y u:ℤ}{w j h H:ℕ}(jp:2≤j)(lo:x≤u)(hi:u+(j:ℤ)≤x+w)(ht:h≤H):
    core x y w h⊆core u y j H:=by
  rintro ω ⟨a,b,ha,hb,P⟩
  obtain ⟨s,t,hs,ht',Q⟩:=P.cross_coord_strip Prod.fst (fun {_ _} e=>adjacent_first_le e)
    (by omega:u+1≤u+(j:ℤ)-1) (by omega) (by omega)
  refine ⟨s,t,hs,ht',Q.mono ?_⟩
  rintro z ⟨⟨color,_,_,yl,yu⟩,xs,xt⟩
  change u+1≤z.1 at xs
  change z.1≤u+(j:ℤ)-1 at xt
  exact ⟨color,by omega,by omega,yl,by omega⟩

theorem split_core (p:Set.Icc (0:ℝ) 1) {n h:ℕ}(np:2≤n):
    (siteLaw p).real (core 0 0 (2*n) h) ≤
      (siteLaw p).real (core 0 0 n h)*(siteLaw p).real (core (n:ℤ) 0 n h):=by
  have left:core 0 0 (2*n) h ⊆ core 0 0 n h:=core_subslab np le_rfl (by push_cast;omega) le_rfl
  have right:core 0 0 (2*n) h ⊆ core (n:ℤ) 0 n h:=core_subslab np (by positivity) (by push_cast;omega) le_rfl
  have dis:Disjoint (strictBox 0 0 n h) (strictBox (n:ℤ) 0 n h):=Set.disjoint_left.mpr
    (fun z a b=>by have l:=a.2.1;have r:=b.1;change z.1<0+(n:ℤ) at l;omega)
  exact (measureReal_mono (fun _ H=>⟨left H,right H⟩ : core 0 0 (2*n) h ⊆ _∩_)).trans_eq
    (Pivotal.measureReal_inter_of_reads p (finite_strict ..) (finite_strict ..) dis (local_core 0 0 n h) (local_core n 0 n h))

#print axioms core_eq
#print axioms split_core
end RectangleBlock
end KiwiLean.R404.Triangular.OrdinaryArms
end
