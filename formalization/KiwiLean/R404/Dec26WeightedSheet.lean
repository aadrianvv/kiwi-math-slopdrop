import KiwiLean.R404.Dec26RectangleGauge

/-! A finite positive Boolean read for separating loops. Each observed
leg has one integer weight. A nonzero closed orbit of the lifted port
graph lifts to a true monochromatic winding walk provided the two real
contacts at a long port can be joined in its own winding chart.
There is no independence hypothesis and no quantization of windings. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set GPSPlane.Cutoff.Moment.Seam LatticeWalkGraph
open scoped Classical
noncomputable section

def Travel (S:Set Site)(x y a b:Site)(k:ℤ):Prop:=
  ∃p:latticeWalkGraph.Walk a b,(∀z∈p.support,z∈S) ∧ differenceScan p x y=k

theorem travel_refl {S:Set Site}(x y a:Site)(ha:a∈S):Travel S x y a a 0:=by
  refine ⟨.nil,by simpa using ha,?_⟩
  simp [differenceScan,scan,SimpleGraph.Walk.darts]

theorem travel_join {S:Set Site}{x y a b c:Site}{u v:ℤ}
    (p:Travel S x y a b u)(q:Travel S x y b c v):Travel S x y a c (u+v):=by
  obtain ⟨p,hp,pw⟩:=p
  obtain ⟨q,hq,qw⟩:=q
  refine ⟨p.append q,fun z hz=>((SimpleGraph.Walk.mem_support_append_iff ..).mp hz).elim (hp z) (hq z),?_⟩
  unfold differenceScan at pw qw ⊢
  rw [scan_append,scan_append]
  omega

variable {ι κ:Type*}
inductive Sheet (src dst:κ→ι)(weight:κ→ℤ)(on:κ→Prop)(i:ι) : ι→ℤ→Prop
  | start : Sheet src dst weight on i i 0
  | move {z:ℤ}(e:κ)(prev:Sheet src dst weight on i (src e) z)(read:on e) :
      Sheet src dst weight on i (dst e) (z+weight e)

def loopVote (src dst:κ→ι)(weight:κ→ℤ)(on:κ→Prop):Prop:=
  ∃i z,z≠0 ∧ Sheet src dst weight on i i z

theorem loopVote_positive {src dst:κ→ι}{weight:κ→ℤ}{u v:κ→Prop}(more:∀i,u i→v i):
    loopVote src dst weight u→loopVote src dst weight v:=by
  rintro ⟨i,z,n,h⟩
  refine ⟨i,z,n,?_⟩
  have grow {j k}(s:Sheet src dst weight u i j k):Sheet src dst weight v i j k:=by
    induction s with
    | start => exact .start
    | move e _ yes ih => exact .move e ih (more e yes)
  exact grow h

/-- All input bits can belong to a single original percolation field.
The finite graph uses only its *positive* crossing bits. Contacts in a
port may be distinct; only their signed transport, not their equality,
is used. No bound on witnesses' winding number is assumed. -/
theorem weighted_loop_realized (src dst:κ→ι)(weight:κ→ℤ)(on:κ→Prop)(P:ι→Set Site)
    (phase:ι→Site→ℤ)(S:Set Site)(x y:Site)
    (sit:∀i,P i⊆S)
    (splice:∀i,∀a∈P i,∀b∈P i,Travel S x y a b (phase i b-phase i a))
    (leg:∀e,on e→∃a∈P (src e),∃b∈P (dst e),
      Travel S x y a b (weight e+phase (dst e) b-phase (src e) a))
    (vote:loopVote src dst weight on):
    ∃a:Site,∃p:latticeWalkGraph.Walk a a,(∀z∈p.support,z∈S) ∧ differenceScan p x y≠0:=by
  obtain ⟨i,z,n,chain⟩:=vote
  have inhabited {j t}(s:Sheet src dst weight on i j t)(nz:t≠0):(P j).Nonempty:=by
    cases s with
    | start => exact (nz rfl).elim
    | move e _ yes =>
      obtain ⟨_,_,b,hb,_⟩:=leg e yes
      exact ⟨b,hb⟩
  obtain ⟨a,ha⟩:=inhabited chain n
  have follow {j k}(s:Sheet src dst weight on i j k):
      ∃b∈P j,Travel S x y a b (k+phase j b-phase i a):=by
    induction s with
    | start => exact ⟨a,ha,by simpa using travel_refl x y a (sit i ha)⟩
    | @move k e _ yes ih =>
      obtain ⟨b,hb,path⟩:=ih
      obtain ⟨v,hv,w,hw,link⟩:=leg e yes
      have actual:=travel_join path (travel_join (splice _ b hb v hv) link)
      refine ⟨w,hw,?_⟩
      convert actual using 1
      omega
  obtain ⟨b,hb,path⟩:=follow chain
  obtain ⟨p,hp,pw⟩:= travel_join path (splice i b hb a ha)
  exact ⟨a,p,hp,by omega⟩

#print axioms weighted_loop_realized
#print axioms loopVote_positive
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
