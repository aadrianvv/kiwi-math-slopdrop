import KiwiLean.R404.Dec23ExteriorFlood
import KiwiLean.R404.TriangularContourBoxes
/-! Wire the *strict* inner square, leaving every original boundary
bit untouched. The four corners can have no shorter-radius lattice
neighbor, so keep them as explicit source portals. This removes the
hypothetical half-plane arm input beside an inner annular edge. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

def wallCorners (c:Site)(r:ℕ):Set Site:={z|(z.1-c.1).natAbs=r ∧ (z.2-c.2).natAbs=r}
def innerPort (c:Site)(r:ℕ):Set Site:=insert c (wallCorners c r)

theorem port_in_box (c:Site)(r:ℕ):innerPort c r⊆boxAround c r:=by
  rintro z (eq|corner)
  · subst z;simp [boxAround,latticeDist_self]
  · change max (z.1-c.1).natAbs (z.2-c.2).natAbs≤r
    rw [corner.1,corner.2,max_self]

theorem inward_noncorner {c z:Site}{r:ℕ}(rp:0<r)(wall:latticeDist c z=r)(regular:z∉wallCorners c r):
    ∃y∈boxAround c (r-1),adjacent y z:=by
  have step(d:ℤ)(dp:0<d.natAbs):∃e:ℤ,|e|=1 ∧ (d+e).natAbs+1=d.natAbs:=by
    cases d with
    | ofNat n=>
      cases n with
      | zero=>exact (Nat.not_lt_zero _ dp).elim
      | succ n=>refine ⟨-1,by norm_num,?_⟩
                rw [show (Int.ofNat (n+1))+(-1)=(n:ℤ) by change ((n+1:ℕ):ℤ)+(-1)=(n:ℤ);push_cast;ring];rfl
    | negSucc n=>exact ⟨1,by norm_num,by omega⟩
  let a:=(z.1-c.1).natAbs
  let b:=(z.2-c.2).natAbs
  change max a b=r at wall
  by_cases amax:a=r
  · have bl:b<r:=lt_of_le_of_ne ((le_max_right _ _).trans wall.le) (fun h=>regular ⟨amax,h⟩)
    obtain ⟨e,unit,less⟩:=step (z.1-c.1) (show 0<a by omega)
    refine ⟨(z.1+e,z.2),?_,adjacent_symm (Or.inl ⟨by simpa only [add_sub_cancel_left] using unit,rfl⟩)⟩
    change max (z.1+e-c.1).natAbs b≤r-1
    rw [show z.1+e-c.1=z.1-c.1+e by ring]
    have le:(z.1-c.1+e).natAbs+1=a:=less
    exact max_le (by omega) (by omega)
  · have al:a<r:=lt_of_le_of_ne ((le_max_left _ _).trans wall.le) amax
    have bm:b=r:=by omega
    obtain ⟨e,unit,less⟩:=step (z.2-c.2) (show 0<b by omega)
    refine ⟨(z.1,z.2+e),?_,adjacent_symm (Or.inr (Or.inl ⟨rfl,by simpa only [add_sub_cancel_left] using unit⟩))⟩
    change max a (z.2+e-c.2).natAbs≤r-1
    rw [show z.2+e-c.2=z.2-c.2+e by ring]
    have le:(z.2-c.2+e).natAbs+1=b:=less
    exact max_le (by omega) (by omega)

theorem last_inner_or_wall {c a b:Site}{r:ℕ}{U:Set Site}(rp:0<r)(W:Walk U a b)
    (start:a∈boxAround c r)(finish:b∉boxAround c (r-1)):
    ∃z∈boxAround c r,Walk (U∩(boxAround c (r-1))ᶜ) z b:=by
  obtain ⟨first,path⟩:=W
  have pass(y:Site)(p:Relation.ReflTransGen (fun u v=>adjacent u v ∧ v∈U) a y):
      y∈boxAround c (r-1) ∨ ∃z∈boxAround c r,Walk (U∩(boxAround c (r-1))ᶜ) z y:=by
    induction p with
    | refl=>
      by_cases inside:a∈boxAround c (r-1)
      · exact Or.inl inside
      · exact Or.inr ⟨a,start,Walk.refl ⟨first,inside⟩⟩
    | @tail x y _ edge ih=>
      by_cases inside:y∈boxAround c (r-1)
      · exact Or.inl inside
      · apply Or.inr
        rcases ih with prev|⟨z,hz,walk⟩
        · have step:=(latticeDist_triangle c x y).trans
            (Nat.add_le_add (show latticeDist c x≤r-1 from prev) (adjacent_latticeDist_le_one edge.1))
          exact ⟨y,(show latticeDist c y≤r by omega),Walk.refl ⟨edge.2,inside⟩⟩
        · exact ⟨z,hz,walk.tail edge.1 ⟨edge.2,inside⟩⟩
  exact (pass b path).resolve_left finish

theorem wired_inner_equivalence {c:Site}{r T:ℕ}{w:Config}(rp:0<r)(rT:r≤T):
    connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T} w ↔
    connects (boxAround c T) (innerPort c r) {y|latticeDist c y=T} (flood (boxAround c (r-1))ᶜ w):=by
  let H:=boxAround c (r-1)
  let D:=boxAround c T
  have subsetHD:H⊆D:=fun y hy=>(show latticeDist c y≤r-1 from hy).trans (by omega)
  constructor
  · rintro ⟨a,hs,b,hb,path⟩
    let V:=openSites (flood Hᶜ w)∩D
    have trueWalk:Walk V a b:=path.mono (by
      rintro y ⟨wl,inD,off⟩
      refine ⟨?_,inD⟩
      simp only [openSites,mem_ofPred_eq,flood]
      split
      · exact wl
      · exact wl)
    by_cases corner:a∈wallCorners c r
    · exact ⟨a,Or.inr corner,b,hb,trueWalk⟩
    have as_:latticeDist c a=r:=by
      have up:latticeDist c a≤r:=hs
      have low:¬latticeDist c a≤r-1:=path.1.2.2
      omega
    obtain ⟨u,inner,step⟩:=inward_noncorner rp as_ corner
    have center:c∈H:=by simp [H,boxAround,latticeDist_self]
    have floodYes:H⊆V:=by
      intro y hy
      refine ⟨?_,subsetHD hy⟩
      simp only [openSites,mem_ofPred_eq,flood]
      split
      · rename_i h;exact (h hy).elim
      · rfl
    have reach:=((walk_boxAround center inner).mono floodYes).tail step trueWalk.1
    exact ⟨c,Or.inl rfl,b,hb,reach.trans trueWalk⟩
  · rintro ⟨a,port,b,hb,path⟩
    have fo:b∉H:=by change ¬latticeDist c b≤r-1;change latticeDist c b=T at hb;omega
    obtain ⟨z,s,trace⟩:=last_inner_or_wall rp path (port_in_box c r port) fo
    refine ⟨z,s,b,hb,trace.mono ?_⟩
    rintro y ⟨⟨wl,inD⟩,off⟩
    exact ⟨by simpa only [openSites,mem_ofPred_eq,flood,ite_eq_left off] using wl,inD,off⟩

#print axioms inward_noncorner
#print axioms wired_inner_equivalence
end KiwiLean.R404.Triangular.ArmMenger