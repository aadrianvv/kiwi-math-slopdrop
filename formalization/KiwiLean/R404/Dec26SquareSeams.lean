import KiwiLean.R404.Dec25CorridorSeamGrid
import KiwiLean.R404.Dec26RectangleGauge
/-! An actual four-sided mesh for a hysteretic winding chart.  At
resolution r the number of POSSIBLE gates in a fixed macroscopic
square is 4N, where (N-1)r may equal the full side length; there is no
area grid of r^{-2} points. Row end points and all four corners included. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section
namespace SquareSeams
abbrev Gate (N:ℕ):=Bool×Bool×Fin N
def swapXY (z:Site):Site:=(z.2,z.1)
def center4 (c:Site)(d r:ℕ){N:ℕ}(i:Gate N):Site:=
  if i.1 then swapXY (center (c.2-2*d) (c.2+2*d) (c.1-2*d) r i.2)
  else center (c.1-2*d) (c.1+2*d) (c.2-2*d) r i.2
theorem gate_count (N:ℕ):Fintype.card (Gate N)=4*N:=by
  simp only [Gate,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

theorem on_discrete_wall {c u v:Site}{d:ℕ}(inside:u∈boxAround c (2*d))
    (leaves:v∉boxAround c (2*d))(edge:adjacent u v):latticeDist c u=2*d:=by
  have t:=latticeDist_triangle c u v
  have uv:=adjacent_latticeDist_le_one edge
  change latticeDist c u≤2*d at inside
  change ¬latticeDist c v≤2*d at leaves
  omega

theorem wall_chart_cover {N d r:ℕ}(pos:0<r)(length:4*d<N*r)(c u:Site)
    (wall:latticeDist c u=2*d):∃i:Gate N,u∈boxAround (center4 c d r i) r:=by
  have bd:4*(d:ℤ)<((N*r:ℕ):ℤ):=by exact_mod_cast length
  change max (u.1-c.1).natAbs (u.2-c.2).natAbs = 2*d at wall
  have boundary:u.1=c.1-2*d ∨ u.1=c.1+2*d ∨ u.2=c.2-2*d ∨ u.2=c.2+2*d:=by omega
  have hor (b:Bool)(eq:u.1=rail (c.1-2*d) (c.1+2*d) b):
      ∃i:Gate N,u∈boxAround (center4 c d r i) r:=by
    obtain ⟨i,_,hit⟩:=row_cover (N:=N) pos eq (show c.2-2*d≤u.2 by omega)
      (show u.2<c.2-2*d+((N*r:ℕ):ℤ) by omega)
    exact ⟨(false,i),hit⟩
  have ver (b:Bool)(eq:u.2=rail (c.2-2*d) (c.2+2*d) b):
      ∃i:Gate N,u∈boxAround (center4 c d r i) r:=by
    have test:(swapXY u).1=rail (c.2-2*d) (c.2+2*d) b:=eq
    obtain ⟨i,_,hit⟩:=row_cover (N:=N) pos test (show c.1-2*d≤(swapXY u).2 by change _≤u.1;omega)
      (show (swapXY u).2<c.1-2*d+((N*r:ℕ):ℤ) by change u.1<_;omega)
    refine ⟨(true,i),?_⟩
    change max _ _ ≤ r at hit ⊢
    rw [max_comm] at hit
    exact hit
  rcases boundary with lo|hi|lo|hi
  · exact hor true lo
  · exact hor false hi
  · exact ver true lo
  exact ver false hi

/-- All exits of the actual witness component are covered by finitely
many short rails. The same transition enters the *inner* d-box of the
new room; the next exit is at radius 2d and not another near gate. -/
theorem move_covered {ρ:Type*}(cent:ρ→Site)(Z:Set Site){N d r:ℕ}
    (scale:0<d)(pos:0<r)(len:4*d<N*r)(cover:∀u∈Z,∃j,u∈boxAround (cent j) d)
    {i:ρ}{u v:Site}(used:u∈Z)(inside:u∈boxAround (cent i) (2*d))
    (out:v∉boxAround (cent i) (2*d))(edge:adjacent u v):
    ∃(j:ρ)(s:Gate N),latticeDist (cent i) u=2*d ∧ u∈boxAround (cent j) d ∧
      u∈boxAround (center4 (cent i) d r s) r ∧ v∈boxAround (cent j) (2*d):=by
  have wall:=on_discrete_wall inside out edge
  obtain ⟨j,hj⟩:=cover u used
  obtain ⟨s,hs⟩:=wall_chart_cover pos len (cent i) u wall
  have tr:=latticeDist_triangle (cent j) u v
  have step:=adjacent_latticeDist_le_one edge
  refine ⟨j,s,wall,hj,hs,?_⟩
  change latticeDist (cent j) u≤d at hj
  change latticeDist (cent j) v≤2*d
  omega

#print axioms move_covered
end SquareSeams
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
