import KiwiLean.R404.Dec26SquareAtlas
import KiwiLean.R404.Dec26DeepTerminals
/-! Remove the geometric chart-existence premise. Rooms are the fixed
d-mesh centres in a bounded window, except for centres within 3d of
either wired anchor. A true contour with 4d anchor clearance is covered
by these rooms, and every single actual gate buffer is tip free. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def idx (d:ℕ)(v:Site):Site:=(v.1/(d:ℤ),v.2/(d:ℤ))
def node (d:ℕ)(j:Site):Site:=((d:ℤ)*j.1,(d:ℤ)*j.2)
private theorem floorerr {d:ℕ}(pd:0<d)(z:ℤ):(z-(d:ℤ)*(z/(d:ℤ))).natAbs≤d:=by
  have P:0<(d:ℤ):=by exact_mod_cast pd
  have er:z-(d:ℤ)*(z/(d:ℤ))=z%(d:ℤ):=by linarith only [Int.mul_ediv_add_emod z (d:ℤ)]
  rw [er]
  have low:=Int.emod_nonneg z P.ne'
  have high:=Int.emod_lt_of_pos z P
  omega
theorem node_close {d:ℕ}(p:0<d)(z:Site):latticeDist (node d (idx d z)) z≤d:=
  max_le (floorerr p z.1) (floorerr p z.2)
theorem node_norm (d:ℕ)(j:Site):latticeDist 0 (node d j)=d*latticeDist 0 j:=by
  change max (((d:ℤ)*j.1)-0).natAbs (((d:ℤ)*j.2)-0).natAbs =
    d*max (j.1-0).natAbs (j.2-0).natAbs
  simp only [sub_zero,Int.natAbs_mul,Int.natAbs_natCast,mul_max]

def indices (K d:ℕ)(x y:Site):Set Site:={j|latticeDist 0 j≤K+1 ∧
  3*d<latticeDist (node d j) x ∧ 3*d<latticeDist (node d j) y}
instance room_finiteness (K d:ℕ)(x y:Site):Fintype (indices K d x y):=
  ((finite_boxAround 0 (K+1)).subset (show indices K d x y ⊆boxAround 0 (K+1) from fun _ m=>m.1)).fintype
def stored (K d:ℕ)(x y:Site)(j:indices K d x y):Site:=node d j.val
theorem actual_cover {K d:ℕ}(pd:0<d){x y z:Site}(bounded:latticeDist 0 z≤K*d)
    (awayX:4*d<latticeDist z x)(awayY:4*d<latticeDist z y):
    ∃j:indices K d x y,z∈boxAround (stored K d x y j) d:=by
  let i:=idx d z
  have small:latticeDist (node d i) z≤d:=node_close pd z
  have reverse:latticeDist z (node d i)≤d:=by rw [latticeDist_comm];exact small
  have nrm:=latticeDist_triangle 0 z (node d i)
  rw [node_norm] at nrm
  have bound:latticeDist 0 i≤K+1:=by
    exact Nat.le_of_mul_le_mul_left (show d*latticeDist 0 i≤d*(K+1) by
      calc d*latticeDist 0 i≤K*d+d:=by omega
           _=d*(K+1):=by ring) pd
  have tx:=latticeDist_triangle z (node d i) x
  have ty:=latticeDist_triangle z (node d i) y
  exact ⟨⟨i,bound,by omega,by omega⟩,small⟩

theorem centers_on_face {N d r:ℕ}(bound:∀i:Fin N,i.val*r≤4*d)(c:Site)(i:Gate N):
    latticeDist c (center4 c d r i)=2*d:=by
  obtain ⟨b,s,k⟩:=i
  have up:(k.val:ℤ)*r≤4*(d:ℤ):=by exact_mod_cast bound k
  have nonneg:0≤(k.val:ℤ)*r:=by positivity
  cases b <;> cases s
  · change max (c.1+2*d-c.1).natAbs (c.2-2*d+(k.val:ℤ)*r-c.2).natAbs=2*d
    omega
  · change max (c.1-2*d-c.1).natAbs (c.2-2*d+(k.val:ℤ)*r-c.2).natAbs=2*d
    omega
  · change max (c.1-2*d+(k.val:ℤ)*r-c.1).natAbs (c.2+2*d-c.2).natAbs=2*d
    omega
  change max (c.1-2*d+(k.val:ℤ)*r-c.1).natAbs (c.2-2*d-c.2).natAbs=2*d
  omega

/-- A fixed grid, genuine factors 4/3/2/1 in its chart sizes, and the
original field S. It suffices that the one actual contour is far from
the two anchors; the rest of the original field need not avoid a seam. -/
theorem signed_grid_read {N K d r h:ℕ}(np:0<N)(pd:0<d)(rp:0<r)
    (length:4*d<N*r)(bound:∀i:Fin N,i.val*r≤4*d)(low:r≤h+1)(high:h+1≤d)
    (S:Set Site)(x y a:Site)(p:latticeWalkGraph.Walk a a)(openP:∀z∈p.support,z∈S)
    (bounded:∀z∈p.support,latticeDist 0 z≤K*d)
    (away:∀z∈p.support,4*d<latticeDist z x ∧ 4*d<latticeDist z y)
    (winds:differenceScan p x y≠0):
    (finiteAtlas (stored K d x y) N d r h).signedPositive S x y:=by
  let Z:Set Site:={z|z∈p.support}
  have cover:∀u∈Z,∃j:indices K d x y,u∈boxAround (stored K d x y j) d:=
    fun u hu=>actual_cover pd (bounded u hu) (away u hu).1 (away u hu).2
  obtain ⟨j,_⟩:=cover a p.start_mem_support
  let : Nonempty (indices K d x y):=⟨j⟩
  have spaces (j:indices K d x y):
      3*d<latticeDist (stored K d x y j) x ∧ 3*d<latticeDist (stored K d x y j) y:=j.property.2
  have gate (i:Port (indices K d x y) N):
      h+1<latticeDist (vertexCenter (stored K d x y) d r i) x ∧
      h+1<latticeDist (vertexCenter (stored K d x y) d r i) y:=by
    have d0:latticeDist (stored K d x y i.1) (vertexCenter (stored K d x y) d r i)=2*d:=
      centers_on_face bound _ i.2.2
    have dx:=latticeDist_triangle (stored K d x y i.1) (vertexCenter (stored K d x y) d r i) x
    have dy:=latticeDist_triangle (stored K d x y i.1) (vertexCenter (stored K d x y) d r i) y
    have both:=spaces i.1
    omega
  apply contour_forces_grid np (stored K d x y) S Z (fun z hz=>openP z hz) pd rp length low cover x y a
    _ _ _ _ p (fun _ hz=>hz) winds
  · intro j; rw [Rect.box_sites]; exact fun m=>not_le_of_gt (spaces j).1 ((show latticeDist _ _≤2*d from m).trans (by omega))
  · intro j; rw [Rect.box_sites]; exact fun m=>not_le_of_gt (spaces j).2 ((show latticeDist _ _≤2*d from m).trans (by omega))
  · intro i; rw [Rect.box_sites]; exact not_le_of_gt (gate i).1
  intro i; rw [Rect.box_sites]; exact not_le_of_gt (gate i).2

#print axioms signed_grid_read
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
