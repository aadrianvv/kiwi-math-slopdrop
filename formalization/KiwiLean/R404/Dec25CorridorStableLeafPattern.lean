import KiwiLean.R404.Dec25CorridorStableLeafAxis
import KiwiLean.R404.Dec25CorridorStarLeaf

/-! A moving Boolean combination of axis-aligned holes, after a terminating
geometric subdivision, has a fixed quadrant pattern on each leaf on the WHOLE
mesh tail. There is no subsequential choice of an interior connection pattern.
For a star the finite union of rectangles has the same index, same pivot
quadrant, and same combinatorial type at every sufficiently fine mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology Classical

def gridSet (X Y:Finset ℝ) (x y:ℝ→ℤ)
    (test:(↥X→Bool)→(↥Y→Bool)→Bool):Set Site:=
  {z|test (fun a=>decide (z.1≤x a)) (fun b=>decide (z.2≤y b))=true}

def gridPattern (w:Window)(X Y:Finset ℝ)
    (test:(↥X→Bool)→(↥Y→Bool)→Bool) (q:Quadrant):Bool:=
  test (fun a=>axisLabel w.l w.r a q.1) (fun b=>axisLabel w.b w.t b q.2)

theorem stable_grid_leaf (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (w:Window)(U:ℕ→Rect)(wr:w.l<w.r)(wt:w.b<w.t)
    (X Y:Finset ℝ)(regularX:∀a∈X,a≠w.l∧a≠w.r)(regularY:∀b∈Y,b≠w.b∧b≠w.t)
    (sx:(levels X w.l w.r).card≤1)(sy:(levels Y w.b w.t).card≤1)
    (x y:ℕ→ℝ→ℤ)
    (lx:Tendsto (fun n=>((U n).xlo:ℝ)/R n) atTop (𝓝 w.l))
    (rx:Tendsto (fun n=>((U n).xhi:ℝ)/R n) atTop (𝓝 w.r))
    (byl:Tendsto (fun n=>((U n).ylo:ℝ)/R n) atTop (𝓝 w.b))
    (typ:Tendsto (fun n=>((U n).yhi:ℝ)/R n) atTop (𝓝 w.t))
    (mx:∀a∈X,Tendsto (fun n=>(x n a:ℝ)/R n) atTop (𝓝 a))
    (my:∀b∈Y,Tendsto (fun n=>(y n b:ℝ)/R n) atTop (𝓝 b)):
    ∃ c:ℕ→Site,∃ d:ℝ×ℝ,d.1∈Ioo w.l w.r ∧ d.2∈Ioo w.b w.t ∧
      Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 d.1) ∧
      Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 d.2) ∧
      ∀ᶠ n in atTop,∀test:(↥X→Bool)→(↥Y→Bool)→Bool,∀z∈(U n).sites,
       (z∈gridSet X Y (x n) (y n) test ↔gridPattern w X Y test (whichSide (c n) z)=true):=by
  obtain ⟨cx,dx,ix,xc,xe⟩:=stable_leaf_axis R rp inf wr X (fun a ha=>(regularX a ha).1)
    (fun a ha=>(regularX a ha).2) sx _ _ x lx rx mx
  obtain ⟨cy,dy,iy,yc,ye⟩:=stable_leaf_axis R rp inf wt Y (fun a ha=>(regularY a ha).1)
    (fun a ha=>(regularY a ha).2) sy _ _ y byl typ my
  refine ⟨fun n=>(cx n,cy n),(dx,dy),ix,iy,xc,yc,?_⟩
  filter_upwards [xe,ye] with n hx hy test z hz
  obtain ⟨l,r,b,t⟩:=hz
  have xeq:(fun a:↥X=>decide (z.1≤x n a))=(fun a:↥X=>axisLabel w.l w.r a (decide (cx n<z.1))):=by
    funext a
    exact hx _ a.property _ l r
  have yeq:(fun a:↥Y=>decide (z.2≤y n a))=(fun a:↥Y=>axisLabel w.b w.t a (decide (cy n<z.2))):=by
    funext a
    exact hy _ a.property _ b t
  change test _ _=true ↔test _ _=true
  rw [xeq,yeq]
  rfl

theorem fixed_star_or_diagonal (U:ℕ→Rect)(D:ℕ→Set Site)(c:ℕ→Site)(χ:Quadrant→Bool)
    (localShape:∀ᶠ n in atTop,∀z∈(U n).sites,z∈D n ↔χ (whichSide (c n) z)=true):
    diagonal χ ∨ ∃q,χ q=true ∧ ∀ᶠ n in atTop,(U n).sites∩D n =
      ⋃k:{k:Quadrant // χ k=true},(spanRect (U n) (c n) q k.val).sites:=by
  rcases classify_patterns χ with yes|⟨q,hq,all⟩
  · exact Or.inl yes
  refine Or.inr ⟨q,hq,?_⟩
  filter_upwards [localShape] with n hn
  ext z
  constructor
  · rintro ⟨uz,dz⟩
    exact mem_iUnion.mpr ⟨⟨whichSide (c n) z,(hn _ uz).mp dz⟩,
      (spanRect_exact ..).mpr ⟨uz,fun h=>h.symm,fun h=>h.symm⟩⟩
  intro good
  obtain ⟨k,hk⟩:=mem_iUnion.mp good
  obtain ⟨uz,box⟩:=(spanRect_exact ..).mp hk
  exact ⟨uz,(hn _ uz).mpr (all k.val k.property _ box)⟩

#print axioms stable_grid_leaf
#print axioms fixed_star_or_diagonal
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

