import KiwiLean.R404.Dec25CorridorCommonStarRooms
import KiwiLean.R404.Dec25CorridorStarLeaf
import KiwiLean.R404.Dec25CorridorSeamTree

/-! A star leaf of a moving rectangular environment is trapped between
two fixed homothetic copies of ONE polygon. The common center lies inside
the actual pivot quadrant of every constituent, and all integer edge
coordinates, including the first admissible layer above a cut, are priced
directly from their limiting coordinates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set Filter
open scoped Topology Classical

def limitingSpan (a b d:ℝ)(q k:Bool):ℝ×ℝ:=
  if q=k then if q then (d,b) else (a,d) else (a,b)
def pivotMid (a b d:ℝ)(q:Bool):ℝ:=if q then (d+b)/2 else (a+d)/2

theorem pivotMid_inside {a b d:ℝ}(ad:a<d)(db:d<b)(q k:Bool):
    (limitingSpan a b d q k).1 < pivotMid a b d q ∧
    pivotMid a b d q < (limitingSpan a b d q k).2:=by
  cases q <;> cases k <;> simp [limitingSpan,pivotMid] <;> constructor <;> linarith

theorem spanAxis_limits (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop)
    (L H C:ℕ→ℤ)(a b d:ℝ)(ad:a<d)(db:d<b)
    (lo:Tendsto (fun n=>(L n:ℝ)/R n) atTop (𝓝 a))
    (hi:Tendsto (fun n=>(H n:ℝ)/R n) atTop (𝓝 b))
    (cl:Tendsto (fun n=>(C n:ℝ)/R n) atTop (𝓝 d)) (q k:Bool):
    Tendsto (fun n=>((spanAxis (L n) (H n) (C n) q k).1:ℝ)/R n) atTop (𝓝 (limitingSpan a b d q k).1) ∧
    Tendsto (fun n=>((spanAxis (L n) (H n) (C n) q k).2:ℝ)/R n) atTop (𝓝 (limitingSpan a b d q k).2):=by
  have inv : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp inf
  have c1 : Tendsto (fun n=>((C n+1:ℤ):ℝ)/R n) atTop (𝓝 d):=by
    simpa only [Int.cast_add,Int.cast_one,add_div,one_div,add_zero] using cl.add inv
  have above:∀ᶠ n in atTop,L n≤C n+1:=by
    filter_upwards [lo.eventually_lt cl ad] with n small
    have lean:L n<C n:=by exact_mod_cast (div_lt_div_iff_of_pos_right (rp n)).mp small
    omega
  have below:∀ᶠ n in atTop,C n≤H n:=by
    filter_upwards [cl.eventually_lt hi db] with n small
    exact_mod_cast ((div_lt_div_iff_of_pos_right (rp n)).mp small).le
  cases q <;> cases k
  · refine ⟨lo,cl.congr' ?_⟩
    filter_upwards [below] with n h
    simp [spanAxis,min_eq_right h]
  · exact ⟨lo,hi⟩
  · exact ⟨lo,hi⟩
  · refine ⟨c1.congr' ?_,hi⟩
    filter_upwards [above] with n h
    simp [spanAxis,max_eq_right h]

def leafAnchor (w:Window)(d:ℝ×ℝ)(q:Quadrant):ℝ×ℝ:=(pivotMid w.l w.r d.1 q.1,pivotMid w.b w.t d.2 q.2)
def leafBounds (w:Window)(d:ℝ×ℝ)(q k:Quadrant):(ℝ×ℝ)×(ℝ×ℝ):=
  let x:=limitingSpan w.l w.r d.1 q.1 k.1
  let y:=limitingSpan w.b w.t d.2 q.2 k.2
  ((x.1,y.1),(x.2,y.2))

theorem moving_star_polygon {I:Type*}[Fintype I] (K:I→Quadrant)(q:Quadrant)
    (R:ℕ→ℝ)(rp:∀n,0<R n)(inf:Tendsto R atTop atTop) (U:ℕ→Rect)(c:ℕ→Site)
    (w:Window)(d:ℝ×ℝ)(dx:d.1∈Ioo w.l w.r)(dy:d.2∈Ioo w.b w.t)
    (xl:Tendsto (fun n=>((U n).xlo:ℝ)/R n) atTop (𝓝 w.l)) (xh:Tendsto (fun n=>((U n).xhi:ℝ)/R n) atTop (𝓝 w.r))
    (yl:Tendsto (fun n=>((U n).ylo:ℝ)/R n) atTop (𝓝 w.b)) (yh:Tendsto (fun n=>((U n).yhi:ℝ)/R n) atTop (𝓝 w.t))
    (cx:Tendsto (fun n=>((c n).1:ℝ)/R n) atTop (𝓝 d.1)) (cy:Tendsto (fun n=>((c n).2:ℝ)/R n) atTop (𝓝 d.2))
    (D:ℕ→Set Site)(actual:∀ᶠ n in atTop,D n=⋃i,(spanRect (U n) (c n) q (K i)).sites):
    let ctr:=leafAnchor w d q
    let a:=fun i=>(leafBounds w d q (K i)).1
    let b:=fun i=>(leafBounds w d q (K i)).2
    (∀i,aboutKernel ctr (a i) (b i)) ∧ ∀τ:ℝ,0<τ → ∀ᶠ n in atTop,
      axialAt (R n) ⁻¹' aboutUnion ctr a b (1-τ) ⊆ D n ∧
      D n ⊆ axialAt (R n) ⁻¹' aboutUnion ctr a b (1+τ):=by
  dsimp only
  have inside(i:I):aboutKernel (leafAnchor w d q) (leafBounds w d q (K i)).1 (leafBounds w d q (K i)).2:=by
    obtain ⟨l,r⟩:=pivotMid_inside dx.1 dx.2 q.1 (K i).1
    obtain ⟨b,t⟩:=pivotMid_inside dy.1 dy.2 q.2 (K i).2
    exact ⟨l,r,b,t⟩
  refine ⟨inside,fun τ tp=>?_⟩
  have ix(i:I):=spanAxis_limits R rp inf _ _ _ _ _ _ dx.1 dx.2 xl xh cx q.1 (K i).1
  have iy(i:I):=spanAxis_limits R rp inf _ _ _ _ _ _ dy.1 dy.2 yl yh cy q.2 (K i).2
  have squeeze:=bracket_star_leaf R rp (fun n i=>spanRect (U n) (c n) q (K i)) _ _ _ inside
    (fun i=>(ix i).1) (fun i=>(ix i).2) (fun i=>(iy i).1) (fun i=>(iy i).2) τ tp
  filter_upwards [squeeze,actual] with n h eq
  rwa [eq]

#print axioms moving_star_polygon
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

