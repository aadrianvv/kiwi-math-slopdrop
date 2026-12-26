import KiwiLean.R404.Dec26IntegerRoomQueries

/-! A single lattice clearance works for every normalized sharp query:
the terminals are integer rectangles and are disjoint before scaling.
No list-size-dependent minimum is needed, and either terminal can
literally contain a marked point. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set
open scoped Classical

theorem sharp_query_lattice_gap (A:Query)(n:ℕ){x y:Site}
    (hx:x∈(room A.left n).sites)(hy:y∈(room A.right n).sites):
    n+1≤latticeDist x y:=by
  let m:ℤ:=((n+1:ℕ):ℤ)
  have mp:0≤m:=Int.natCast_nonneg _
  have gap:=positive_axis_gap A.left_active A.right_active A.apart
  change (A.left.xhi:ℝ)+1≤A.right.xlo ∨ (A.right.xhi:ℝ)+1≤A.left.xlo ∨
    (A.left.yhi:ℝ)+1≤A.right.ylo ∨ (A.right.yhi:ℝ)+1≤A.left.ylo at gap
  have up {l h:ℤ}(step:(l:ℝ)+1≤h):l*m+m≤h*m:=by
    have d:l+1≤h:=by exact_mod_cast step
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right d mp
  obtain ⟨lx,rx,ly,ry⟩:=hx
  obtain ⟨Lx,Rx,Ly,Ry⟩:=hy
  change A.left.xlo*m≤x.1 at lx
  change x.1≤A.left.xhi*m at rx
  change A.left.ylo*m≤x.2 at ly
  change x.2≤A.left.yhi*m at ry
  change A.right.xlo*m≤y.1 at Lx
  change y.1≤A.right.xhi*m at Rx
  change A.right.ylo*m≤y.2 at Ly
  change y.2≤A.right.yhi*m at Ry
  change n+1≤max (y.1-x.1).natAbs (y.2-x.2).natAbs
  rcases gap with h|h|h|h
  · have hh:=up h;apply le_trans _ (le_max_left ..);omega
  · have hh:=up h;apply le_trans _ (le_max_left ..);omega
  · have hh:=up h;apply le_trans _ (le_max_right ..);omega
  have hh:=up h;apply le_trans _ (le_max_right ..);omega

private def rectTuple (D:Rect):ℤ×ℤ×ℤ×ℤ:=(D.xlo,D.xhi,D.ylo,D.yhi)

private theorem rectTuple_inj:Function.Injective rectTuple:=by
  intro a b h
  cases a;cases b
  simp_all [rectTuple]

theorem countable_sharp_queries : Countable Query:=by
  let : Countable Rect:=Function.Injective.countable rectTuple_inj
  let data (A:Query):Rect×Rect×Rect×Bool:=(A.domain,A.left,A.right,A.colour)
  have inj:Function.Injective data:=by
    intro a b h;cases a;cases b
    simp_all [data]
  exact Function.Injective.countable inj

#print axioms sharp_query_lattice_gap
#print axioms countable_sharp_queries
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
