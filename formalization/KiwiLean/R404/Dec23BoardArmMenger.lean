import KiwiLean.R404.Dec23PairCut
import KiwiLean.R404.TriangularPivotalArmEvents
/-! Read back finite vertex Menger in the *literal* percolation arm model:
the realizations are disjoint finite site paths in the same box, not an
extra landing or separation assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger
open scoped Classical

abbrev Board (c:Site)(t:ℕ):= ↥(boxAround c t)
def edges {c:Site}{t:ℕ}(x y:Board c t):Prop:=adjacent x.val y.val
def inner (c:Site)(r t:ℕ):Set (Board c t):={x|x.val∈boxAround c r}
def outer (c:Site)(t:ℕ):Set (Board c t):={x|latticeDist c x.val=t}
def usable (c:Site)(t:ℕ)(U:Set Site):Set (Board c t):={x|x.val∈U}

def routes (k:ℕ)(c:Site)(r t:ℕ)(U:Set Site):Prop:=
  Packs k (gated edges (usable c t U)) (inner c r t∩usable c t U) (outer c t∩usable c t U)

theorem routes_of_bundle {k r t:ℕ}{c:Site}{U:Set Site}
    (W:ColorArmBundle (Fin k) (fun _=>U) c r t):routes k c r t U:=by
  choose len u ini fin edge zone using fun i=>(W.walk i).exists_path
  let idx(i:Fin k)(j:ℕ):Fin (len i+1):=⟨min j (len i),by have h:=min_le_right j (len i);omega⟩
  let v(i:Fin k)(j:ℕ):Board c t:=⟨u i (idx i j),(W.colored i (zone i _)).2⟩
  have idx0(i:Fin k):idx i 0=0:=by apply Fin.ext;simp [idx]
  have idxN(i:Fin k):idx i (len i)=Fin.last (len i):=by apply Fin.ext;simp [idx]
  let P(i:Fin k):Track (gated edges (usable c t U)) (inner c r t∩usable c t U) (outer c t∩usable c t U):={
    len:=len i,site:=v i
    first:=by
      change u i (idx i 0)∈boxAround c r ∧ u i (idx i 0)∈U
      rw [idx0,ini]
      exact ⟨W.starts i,(W.colored i (W.walk i).1).1⟩
    last:=by
      change latticeDist c (u i (idx i (len i)))=t ∧ u i (idx i (len i))∈U
      rw [idxN,fin]
      exact ⟨W.ends i,(W.colored i (W.walk i).target_mem).1⟩
    step:=by
      intro j jl
      right
      refine ⟨(W.colored i (zone i _)).1,(W.colored i (zone i _)).1,?_⟩
      let z:Fin (len i):=⟨j,jl⟩
      have l:idx i j=z.castSucc:=by apply Fin.ext;exact min_eq_left jl.le
      have h:idx i (j+1)=z.succ:=by apply Fin.ext;exact min_eq_left jl
      change adjacent (u i (idx i j)) (u i (idx i (j+1)))
      rw [l,h]
      exact edge i z }
  refine ⟨P,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨a,_,wa⟩ ⟨b,_,wb⟩
  have zi:x.val∈W.region i:=by rw [←wa];exact zone i _
  have zj:x.val∈W.region j:=by rw [←wb];exact zone j _
  exact Set.disjoint_left.mp (W.disjoint ne) zi zj

theorem bundle_of_routes {k r t:ℕ}{c:Site}{U:Set Site}
    (h:routes k c r t U):Nonempty (ColorArmBundle (Fin k) (fun _=>U) c r t):=by
  obtain ⟨P,dis⟩:=h
  let R(i:Fin k):Set Site:=Subtype.val '' (P i).used
  have mem(i:Fin k)(j:ℕ)(b:j≤(P i).len):((P i).site j).val∈R i:=
    ⟨(P i).site j,⟨j,b,rfl⟩,rfl⟩
  refine ⟨⟨R,fun i=>((P i).site 0).val,fun i=>((P i).site (P i).len).val,?_,?_,?_,?_,?_⟩⟩
  · intro i j ne;apply Set.disjoint_left.mpr
    rintro z ⟨x,hx,xz⟩ ⟨y,hy,yz⟩
    exact Set.disjoint_left.mp (dis ne) hx ((Subtype.ext (xz.trans yz.symm):x=y) ▸ hy)
  · rintro i z ⟨x,u,rfl⟩
    exact ⟨used_open (P i) u,x.property⟩
  · exact fun i=>(P i).first.1
  · exact fun i=>(P i).last.1
  · intro i
    have walk(j:ℕ)(b:j≤(P i).len):Walk (R i) ((P i).site 0).val ((P i).site j).val:=by
      induction j with
      | zero=>exact Walk.refl (mem i 0 (Nat.zero_le _))
      | succ j ih=>
        have prev:=ih (by omega)
        rcases (P i).step j (by omega) with same|e
        · rwa [←same]
        · exact prev.tail e.2.2 (mem i _ b)
    exact walk _ le_rfl

#print axioms routes_of_bundle
#print axioms bundle_of_routes
end KiwiLean.R404.Triangular.ArmMenger