import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic
import KiwiLean.R404.TriangularPivotalArmEvents
import KiwiLean.R404.Dec23GPSPhysicalClockArms
import KiwiLean.R404.Dec23GPSLocalPivotArms
import KiwiLean.R404.TriangularPivotalProducts
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Ring.GeomSum
/-! An elementary finite *vertex* Menger argument for a directed board,
allowing intersecting terminal sets and length-zero walks. A Hall matching
on the sites plus k marked auxiliary vertices is a permutation; cutting
its orbits at the marked vertices recovers mutually vertex-disjoint tracks. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

structure Track {V:Type*}(E:V→V→Prop)(A B:Set V) where
  len : ℕ
  site : ℕ→V
  first : site 0∈A
  last : site len∈B
  step : ∀j<len,site j=site (j+1) ∨ E (site j) (site (j+1))

def Track.used {V:Type*}{E:V→V→Prop}{A B:Set V}(t:Track E A B):Set V:=
  {x|∃n≤t.len,t.site n=x}

def Packs {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Prop:=
  ∃P:Fin k→Track E A B,Pairwise (Disjoint on (fun i=>(P i).used))

def survives {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Prop:=
  ∀Z:Finset V,Z.card<k→∃P:Track E A B,Disjoint P.used (Z:Set V)

def arrow {V:Type*}(k:ℕ)(E:V→V→Prop)(A B:Set V):Fin k⊕V→Fin k⊕V→Prop
  | .inl _,.inl _=>False
  | .inl _,.inr x=>x∈A
  | .inr x,.inl _=>x∈B
  | .inr x,.inr y=>x=y ∨ E x y

theorem hall_from_survival {V:Type*}[Fintype V]{E:V→V→Prop}{A B:Set V}{k:ℕ}(H:survives k E A B):
    ∃f:Fin k⊕V→Fin k⊕V,Injective f ∧ ∀x,arrow k E A B x (f x):=by
  let T:=Fin k⊕V
  let adj(x:T):Finset T:=Finset.univ.filter (arrow k E A B x)
  obtain ⟨f,inj,ok⟩:= (Finset.all_card_le_biUnion_card_iff_existsInjective' adj).mp (by
    intro S
    let N:=S.biUnion adj
    have mem {x y:T}(hx:x∈S)(e:arrow k E A B x y):y∈N:=
      Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩⟩
    have keep:S.toRight⊆N.toRight:=by
      intro x hx;apply Finset.mem_toRight.mpr
      exact mem (Finset.mem_toRight.mp hx) (Or.inl rfl)
    have size:=Finset.card_le_card keep
    have cap:S.toLeft.card≤k:=by simpa only [Fintype.card_fin] using Finset.card_le_univ S.toLeft
    have c0:=S.card_toLeft_add_card_toRight
    have c1:=N.card_toLeft_add_card_toRight
    change S.card≤N.card
    by_contra! contra
    have pos:0<S.toLeft.card:=by omega
    obtain ⟨i,ii⟩:=Finset.card_pos.mp pos
    let Z:=N.toRight\S.toRight
    have zl:Z.card<k:=by rw [show Z=N.toRight\S.toRight from rfl,Finset.card_sdiff_of_subset keep];omega
    obtain ⟨P,avoid⟩:=H Z zl
    have nz(n:ℕ)(nb:n≤P.len):P.site n∉Z:=fun hit=>Set.disjoint_left.mp avoid ⟨n,nb,rfl⟩ hit
    have stay(n:ℕ)(nb:n≤P.len):P.site n∈S.toRight:=by
      induction n with
      | zero=>
        have inN:=Finset.mem_toRight.mpr (mem (Finset.mem_toLeft.mp ii) (y:=Sum.inr (P.site 0)) P.first)
        by_contra out;exact nz 0 nb (Finset.mem_sdiff.mpr ⟨inN,out⟩)
      | succ n ih=>
        have prev:=ih (by omega)
        have inN:=Finset.mem_toRight.mpr (mem (Finset.mem_toRight.mp prev) (y:=Sum.inr (P.site (n+1))) (P.step n (by omega)))
        by_contra out;exact nz _ nb (Finset.mem_sdiff.mpr ⟨inN,out⟩)
    have all:N.toLeft=Finset.univ:=Finset.eq_univ_of_forall (fun i=>Finset.mem_toLeft.mpr
      (mem (Finset.mem_toRight.mp (stay P.len le_rfl)) (y:=Sum.inl i) P.last))
    have full:N.toLeft.card=k:=by rw [all,Finset.card_univ,Fintype.card_fin]
    omega)
  exact ⟨f,inj,fun x=>(Finset.mem_filter.mp (ok x)).2⟩

#print axioms hall_from_survival
end KiwiLean.R404.VertexMenger

/-! Read back the finite Hall transversal as disjoint source–target routes.
No undirectedness, nonempty terminal sets, or a-priori position of terminals
is assumed. A failed two-path test therefore has an honest one-site cut. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

theorem tracks_from_permutation {V:Type*}[Fintype V]{E:V→V→Prop}{A B:Set V}{k:ℕ}
    (f:Fin k⊕V→Fin k⊕V)(inj:Injective f)(steps:∀u,arrow k E A B u (f u)):
    Packs k E A B:=by
  let seq(i:Fin k)(n:ℕ):Fin k⊕V:=f^[n] (Sum.inl i)
  have succ (i:Fin k)(n:ℕ):seq i (n+1)=f (seq i n):=Function.iterate_succ_apply' _ _ _
  have returns(i:Fin k):∃n:ℕ,∃j:Fin k,seq i (n+1)=Sum.inl j:=by
    obtain ⟨m,mp,per⟩:=inj.mem_periodicPts (Sum.inl i)
    rcases m with _|n
    · omega
    · exact ⟨n,i,per⟩
  let N (i:Fin k):=Nat.find (returns i)
  have endMark(i:Fin k):∃j:Fin k,seq i (N i+1)=Sum.inl j:=Nat.find_spec (returns i)
  have stay (i:Fin k)(n:ℕ)(h:n<N i):∃x:V,seq i (n+1)=Sum.inr x:=by
    cases q:seq i (n+1) with
    | inr x=>exact ⟨x,rfl⟩
    | inl j=>exact (Nat.find_min (returns i) h ⟨j,q⟩).elim
  have pos(i:Fin k):0<N i:=by
    by_contra! h
    obtain ⟨j,z⟩:=endMark i
    rw [show N i=0 by omega,succ] at z
    change f (Sum.inl i)=Sum.inl j at z
    have e:=steps (Sum.inl i);rw [z] at e;exact e
  let path(i:Fin k)(n:ℕ):V:=if h:n<N i then Classical.choose (stay i n h) else Classical.choose (stay i 0 (pos i))
  have psite(i:Fin k)(n:ℕ)(h:n<N i):seq i (n+1)=Sum.inr (path i n):=by
    unfold path;rw [dite_eq_left h];exact Classical.choose_spec (stay i n h)
  let P (i:Fin k):Track E A B:= {
    len:=N i-1,site:=path i
    first:=by
      have q:=psite i 0 (pos i);rw [succ] at q
      change f (Sum.inl i)=Sum.inr (path i 0) at q
      have e:=steps (Sum.inl i);rwa [q] at e
    last:=by
      obtain ⟨j,endp⟩:=endMark i
      have q:=psite i (N i-1) (by have z:=pos i;omega)
      rw [show N i-1+1=N i by have z:=pos i;omega] at q
      rw [succ,q] at endp
      have e:=steps (Sum.inr (path i (N i-1)));rwa [endp] at e
    step:=by
      intro t ht
      have a:=psite i t (by omega)
      have b:=psite i (t+1) (by omega)
      rw [succ i (t+1),a] at b
      have e:=steps (Sum.inr (path i t));rwa [b] at e }
  have uniq {i j:Fin k}{m n:ℕ}(mn:m≤n)(nh:n<N j)
      (equal:seq i (m+1)=seq j (n+1)):i=j:=by
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le mn
    have cancel:Sum.inl i=f^[d] (Sum.inl j):=by
      apply inj.iterate (m+1)
      change seq i (m+1)=_
      rw [←Function.iterate_add_apply,show m+1+d=m+d+1 by omega]
      exact equal
    cases d with
    | zero=>exact Sum.inl.inj cancel
    | succ d=>
      have xx:seq j (d+1)=Sum.inl i:=cancel.symm
      exact (Nat.find_min (returns j) (show d<N j by omega) ⟨i,xx⟩).elim
  refine ⟨P,?_⟩
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro x ⟨m,mh,hx⟩ ⟨n,nh,hy⟩
  change m≤N i-1 at mh;change n≤N j-1 at nh
  have mb:m<N i:=by have z:=pos i;omega
  have nb:n<N j:=by have z:=pos j;omega
  change path i m=x at hx;change path j n=x at hy
  have eq:seq i (m+1)=seq j (n+1):=(psite i m mb).trans ((congrArg Sum.inr (hx.trans hy.symm)).trans (psite j n nb).symm)
  rcases le_total m n with h|h
  · exact ne (uniq h nb eq)
  · exact ne (uniq h mb eq.symm).symm

theorem packs_of_survives {V:Type*}[Fintype V]{E:V→V→Prop}{A B:Set V}{k:ℕ}(h:survives k E A B):
    Packs k E A B:=by
  obtain ⟨f,inj,move⟩:=hall_from_survival h
  exact tracks_from_permutation f inj move

theorem small_vertex_cut {V:Type*}[Fintype V]{E:V→V→Prop}{A B:Set V}{k:ℕ}(fail:¬Packs k E A B):
    ∃Z:Finset V,Z.card<k ∧ ∀P:Track E A B,∃x∈P.used,x∈Z:=by
  by_contra! no
  apply fail
  apply packs_of_survives
  intro Z zl
  obtain ⟨P,miss⟩:=no Z zl
  exact ⟨P,Set.disjoint_left.mpr (fun x hx hZ=>miss x hx hZ)⟩

#print axioms tracks_from_permutation
#print axioms small_vertex_cut
end KiwiLean.R404.VertexMenger

/-! One-site changes of k disjoint paths. An actual changed k-path test
gives a single ordinary connectivity pivotal with at most k-1 other
occupied vertices declared unavailable. For two paths this is at most one
defect, irrespective of how close the paths are or how often they meet
alternative routes. -/
noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

def gated {V:Type*}(E:V→V→Prop)(U:Set V)(x y:V):Prop:=x∈U ∧ y∈U ∧ E x y

theorem used_open {V:Type*}{E:V→V→Prop}{A B U:Set V}
    (P:Track (gated E U) (A∩U) (B∩U)):P.used⊆U:=by
  rintro x ⟨n,ln,rfl⟩
  induction n with
  | zero=>exact P.first.2
  | succ n ih=>
    rcases P.step n (by omega) with e|e
    · exact e ▸ ih (by omega)
    · exact e.2.1

def avoidTrack {V:Type*}(E:V→V→Prop)(A B U:Set V)(Z:Finset V):Prop:=
  ∃P:Track (gated E U) (A∩U) (B∩U),Disjoint P.used (Z:Set V)

/-- The genuine k-path test cannot be killed by fewer than k site
deletions; with the Hall implication this gives finite vertex Menger. -/
theorem avoids_small {V:Type*}{E:V→V→Prop}{A B:Set V}{k:ℕ}(pack:Packs k E A B):
    survives k E A B:=by
  classical
  obtain ⟨P,dis⟩:=pack
  intro Z zl
  by_contra! h
  have meet (i:Fin k):∃x:↥Z,x.val∈(P i).used:=by
    by_contra! miss
    apply h (P i)
    exact Set.disjoint_left.mpr (fun x hx inZ=>miss ⟨x,inZ⟩ hx)
  choose hit ok using meet
  have inj:Injective hit:=by
    intro i j eq
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (ok i) (by rw [eq];exact ok j)
  have size:=Fintype.card_le_of_injective hit inj
  simp only [Fintype.card_fin,Fintype.card_coe] at size
  omega

theorem single_site_pivot_after_deleting {V:Type*}[Fintype V]{E:V→V→Prop}{A B U:Set V}{v:V}{k:ℕ}
    (success:Packs k (gated E (insert v U)) (A∩insert v U) (B∩insert v U))
    (off:¬Packs k (gated E U) (A∩U) (B∩U)):
    ∃Z:Finset V,Z.card<k ∧ (Z:Set V)⊆U ∧ avoidTrack E A B (insert v U) Z ∧ ¬avoidTrack E A B U Z:=by
  obtain ⟨Y,yl,cut⟩:=small_vertex_cut off
  let Z:=Y.filter (·∈U)
  have zl:Z.card<k:=(Y.card_filter_le _).trans_lt yl
  refine ⟨Z,zl,(fun _ hx=>(Finset.mem_filter.mp hx).2),avoids_small success Z zl,?_⟩
  rintro ⟨P,avoid⟩
  obtain ⟨x,hit,mem⟩:=cut P
  exact Set.disjoint_left.mp avoid hit (Finset.mem_filter.mpr ⟨mem,used_open P hit⟩)

#print axioms avoids_small
#print axioms single_site_pivot_after_deleting
end KiwiLean.R404.VertexMenger

noncomputable section
namespace KiwiLean.R404.VertexMenger
open Set Function Relation
open scoped Classical

def retag {V:Type*}{E:V→V→Prop}{A B U W:Set V}(P:Track (gated E U) (A∩U) (B∩U))
    (ok:P.used⊆W):Track (gated E W) (A∩W) (B∩W):={
  len:=P.len,site:=P.site
  first:=⟨P.first.1,ok ⟨0,Nat.zero_le _,rfl⟩⟩
  last:=⟨P.last.1,ok ⟨_,le_rfl,rfl⟩⟩
  step:=by
    intro j h
    rcases P.step j h with eq|e
    · exact Or.inl eq
    · exact Or.inr ⟨ok ⟨j,h.le,rfl⟩,ok ⟨j+1,h,rfl⟩,e.2.2⟩ }

theorem avoid_iff_one {V:Type*}{E:V→V→Prop}{A B U:Set V}(Z:Finset V):
    avoidTrack E A B U Z ↔ Packs 1 (gated E (U\(Z:Set V))) (A∩(U\(Z:Set V))) (B∩(U\(Z:Set V))):=by
  constructor
  · rintro ⟨P,avoid⟩
    refine ⟨fun _=>retag P (fun x hx=>⟨used_open P hx,fun hz=>Set.disjoint_left.mp avoid hx hz⟩),?_⟩
    intro i j ne;exact (ne (Subsingleton.elim _ _)).elim
  · rintro ⟨P,_⟩
    let Q:=P 0
    refine ⟨retag Q (fun x hx=>(used_open Q hx).1),?_⟩
    exact Set.disjoint_left.mpr fun x hx hz=>(used_open Q hx).2 hz

#print axioms avoid_iff_one
end KiwiLean.R404.VertexMenger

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

/-! An actual positive directed pivot of the unordered 2+2 four-arm
event necessarily witnesses ordinary connectivity pivotality after removal
of AT MOST ONE other occupied vertex (the same held vertex in both colors
of the pivotal site). This includes adjacent equal-color arms. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal
open scoped Classical

private def pick {κ ι:Type*}{color:κ→Set Site}{c:Site}{r t:ℕ}
    (W:ColorArmBundle κ color c r t)(f:ι→κ)(inj:Injective f):
    ColorArmBundle ι (fun i=>color (f i)) c r t:=
  ⟨W.region ∘ f,W.source ∘ f,W.target ∘ f,fun _ _ ne=>W.disjoint (fun e=>ne (inj e)),
      fun i=>W.colored (f i),fun i=>W.starts (f i),fun i=>W.ends (f i),fun i=>W.walk (f i)⟩

private def widen {k r t:ℕ}{c:Site}{U V:Set Site}(uv:U⊆V)
    (W:ColorArmBundle (Fin k) (fun _=>U) c r t):ColorArmBundle (Fin k) (fun _=>V) c r t:=
  {W with colored:=fun i _ hx=>⟨uv (W.colored i hx).1,(W.colored i hx).2⟩}

theorem four_iff_two_pairs {w:Config}{c:Site}{t:ℕ}:FourBox w c t ↔
    Nonempty (ColorArmBundle (Fin 2) (fun _=>openSites w) c 1 t) ∧
    Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false}) c 1 t):=by
  constructor
  · rintro ⟨W⟩;exact ⟨⟨pick W Sum.inl Sum.inl_injective⟩,⟨pick W Sum.inr Sum.inr_injective⟩⟩
  · rintro ⟨⟨O⟩,⟨C⟩⟩
    exact join_closed O ⟨C.region 0,C.region 1,C.source 0,C.source 1,C.target 0,C.target 1,
      C.disjoint (by decide:(0:Fin 2)≠1),C.colored 0,C.colored 1,C.starts 0,C.starts 1,C.ends 0,C.ends 1,C.walk 0,C.walk 1⟩

theorem positive_pivot_one_defect {w:Config}{c:Site}{t:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t):
    let U:=usable c t (openSites (update w x.val false))
    ∃Z:Finset (Board c t),Z.card≤1 ∧ (Z:Set (Board c t))⊆U ∧
       avoidTrack edges (inner c 1 t) (outer c t) (insert x U) Z ∧
       ¬avoidTrack edges (inner c 1 t) (outer c t) U Z:=by
  let _:Fintype (Board c t):=(finite_boxAround c t).fintype
  let U:=usable c t (openSites (update w x.val false))
  obtain ⟨⟨O⟩,⟨C⟩⟩:=four_iff_two_pairs.mp yes
  have monotone:{z:Site|update w x.val true z=false}⊆{z:Site|update w x.val false z=false}:=by
    intro z hz
    by_cases q:z=x.val
    · subst z;simp at hz
    · simpa only [Set.mem_ofPred_eq,Function.update_of_ne q] using hz
  have noPair:¬routes 2 c 1 t (openSites (update w x.val false)):=by
    intro existsPair
    exact no (four_iff_two_pairs.mpr ⟨bundle_of_routes existsPair,⟨widen monotone C⟩⟩)
  have update_eq:usable c t (openSites (update w x.val true))=insert x U:=by
    ext z
    by_cases q:z=x
    · subst z;simp [usable,openSites]
    · have diff:z.val≠x.val:=fun e=>q (Subtype.ext e)
      simp [usable,U,openSites,q,Function.update_of_ne diff]
  have truePair:=routes_of_bundle O
  unfold routes at truePair noPair
  rw [update_eq] at truePair
  obtain ⟨Z,small,sub,success,off⟩:=single_site_pivot_after_deleting truePair noPair
  exact ⟨Z,by omega,sub,success,off⟩

#print axioms four_iff_two_pairs
#print axioms positive_pivot_one_defect
end KiwiLean.R404.Triangular.ArmMenger


/-! Close the one exceptional *actual* occupied vertex outside the pivot.
All protected boxes then carry bona fide alternating-type open/closed
flanks in that single-defect field. In a box not reaching the exception,
the original field and this field agree exactly. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Relation VertexMenger Pivotal GPSLocal
open scoped Classical

def kill {c:Site}{t:ℕ}(Z:Finset (Board c t))(w:Config):Config:=
  fun y=>if y∈Subtype.val '' (Z:Set (Board c t)) then false else w y

theorem usable_kill {c:Site}{t:ℕ}(Z:Finset (Board c t))(w:Config):
    usable c t (openSites (kill Z w))=usable c t (openSites w)\(Z:Set (Board c t)):=by
  ext x
  by_cases z:x∈Z <;> simp [usable,openSites,kill,z]

theorem commute_kill {c:Site}{t:ℕ}{Z:Finset (Board c t)}{x:Board c t}(out:x∉Z)(w:Config)(b:Bool):
    kill Z (update w x.val b)=update (kill Z w) x.val b:=by
  funext y
  by_cases q:y=x.val
  · subst y
    have non:x.val∉Subtype.val '' (Z:Set (Board c t)):=by rintro ⟨z,h,e⟩;exact out ((Subtype.ext e:z=x) ▸ h)
    simp [kill,non]
  · simp only [kill,Function.update_of_ne q]

theorem one_iff_connects {w:Config}{c:Site}{r t:ℕ}:
    routes 1 c r t (openSites w) ↔ connects (boxAround c t) (boxAround c r) {y|latticeDist c y=t} w:=by
  constructor
  · intro h;obtain ⟨W⟩:=bundle_of_routes h
    exact ⟨W.source 0,W.starts 0,W.target 0,W.ends 0,(W.walk 0).mono (W.colored 0)⟩
  · rintro ⟨x,hx,y,hy,wk⟩
    apply routes_of_bundle
    refine ⟨fun _=>openSites w∩boxAround c t,fun _=>x,fun _=>y,?_,fun _=>Subset.rfl,fun _=>hx,fun _=>hy,fun _=>wk⟩
    intro i j ne;exact (ne (Subsingleton.elim _ _)).elim

theorem avoid_iff_masked_connects {w:Config}{c:Site}{r t:ℕ}(Z:Finset (Board c t)):
    avoidTrack edges (inner c r t) (outer c t) (usable c t (openSites w)) Z ↔
    connects (boxAround c t) (boxAround c r) {y|latticeDist c y=t} (kill Z w):=by
  rw [←one_iff_connects,avoid_iff_one,routes,usable_kill]

theorem real_pivot_in_one_defect_field {w:Config}{c:Site}{t:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      connects (boxAround c t) (boxAround c 1) {y|latticeDist c y=t} (update (kill Z w) x.val true) ∧
      ¬connects (boxAround c t) (boxAround c 1) {y|latticeDist c y=t} (update (kill Z w) x.val false):=by
  obtain ⟨Z,zl,sub,hit,miss⟩:=positive_pivot_one_defect x yes no
  have out:x∉Z:=by intro hz;have red:=sub hz;simp [usable,openSites] at red
  have up:usable c t (openSites (update w x.val true))=insert x (usable c t (openSites (update w x.val false))):=by
    ext z;by_cases eq:z=x
    · subst z;simp [usable,openSites]
    · have diff:z.val≠x.val:=fun e=>eq (Subtype.ext e)
      simp [usable,openSites,eq,Function.update_of_ne diff]
  rw [←up] at hit
  rw [avoid_iff_masked_connects,commute_kill out] at hit miss
  refine ⟨Z,zl,out,?_,hit,miss⟩
  intro z hz
  have ne:z.val≠x.val:=fun eq=>out ((Subtype.ext eq:z=x) ▸ hz)
  simpa only [usable,openSites,Set.mem_ofPred_eq,Function.update_of_ne ne] using sub hz

theorem two_pairs_force_local_arms_with_one_defect {w:Config}{c:Site}{t s:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t)
    (s2:2≤s)(room:boxAround x.val (s+1)⊆boxAround c t)
    (away:Disjoint (boxAround x.val (s+1)) (boxAround c 1∪{y|latticeDist c y=t})):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      (∃L H:OpenFlank (update (kill Z w) x.val false) x.val s,Disjoint L.region H.region) ∧
      TwoClosedArms (update (kill Z w) x.val false) x.val 2 s:=by
  obtain ⟨Z,zl,out,actual,pos,neg⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,zl,out,actual,protected_pivot_arms s2 room away pos neg⟩


theorem real_alternating_arms_after_one_defect {w:Config}{c:Site}{t s:ℕ}(x:Board c t)
    (yes:FourBox (update w x.val true) c t)(no:¬FourBox (update w x.val false) c t)
    (s2:2≤s)(room:boxAround x.val (s+1)⊆boxAround c t)
    (away:Disjoint (boxAround x.val (s+1)) (boxAround c 1∪{y|latticeDist c y=t})):
    ∃Z:Finset (Board c t),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧ physicalArms x.val s (kill Z w):=by
  obtain ⟨Z,zl,out,actual,pos,neg⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,zl,out,actual,physical_pivot s2 room away pos neg⟩

#print axioms real_alternating_arms_after_one_defect

#print axioms real_pivot_in_one_defect_field
#print axioms two_pairs_force_local_arms_with_one_defect
end KiwiLean.R404.Triangular.ArmMenger
/-! Two halves of a *simple* path from outside to outside that enters an
inner box give two disjoint arms traversing the actual annulus. Intersecting
two half-paths at the center is harmless because that point is deleted
before the disjointness claim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal SimpleGraph
open scoped Classical

private theorem armlet {U:Set Site}{c a b:Site}{s t:ℕ}(sp:0<s)(st:s≤t)
    (w:Walk U a b)(inner:a∈boxAround c (s-1))(outer:b∉boxAround c t):
    ∃A B,latticeDist c A=s ∧ latticeDist c B=t ∧
      Walk ((U∩(boxAround c (s-1))ᶜ)∩boxAround c t) A B:=by
  have far0:b∉boxAround c (s-1):=fun h=>outer ((show latticeDist c b≤s-1 from h).trans (by omega))
  obtain ⟨A,aa,u⟩:=after_last_inner sp w inner far0
  obtain ⟨B,bb,v⟩:=walk_first_hit_radius_prefix u (show A∈boxAround c t from aa.le.trans st) outer
  exact ⟨A,B,aa,bb,v⟩

theorem two_arms_of_transit {a b c:Site}{s t:ℕ}{U:Set Site}(sp:0<s)(st:s≤t)
    (p:latticeWalkGraph.Walk a b)(simple:p.IsPath)(covered:∀v∈p.support,v∈U)
    (left:a∉boxAround c t)(right:b∉boxAround c t)
    (through:∃z∈p.support,z∈boxAround c (s-1)):
    Nonempty (ColorArmBundle (Fin 2) (fun _=>U∩(boxAround c (s-1))ᶜ) c s t):=by
  obtain ⟨z,used,inside⟩:=through
  obtain ⟨k,atK,bound⟩:=SimpleGraph.Walk.mem_support_iff_exists_getVert.mp used
  let L:=p.getVert '' Icc 0 k
  let H:=p.getVert '' Icc k p.length
  have wL:Walk L z a:=by
    have q:=(Pivotal.walk_interval p (Nat.zero_le k) bound).symm
    rwa [atK,p.getVert_zero] at q
  have wH:Walk H z b:=by
    have q:=Pivotal.walk_interval p bound le_rfl
    rwa [atK,p.getVert_length] at q
  obtain ⟨l₁,l₂,ls,le,low⟩:=armlet sp st wL inside left
  obtain ⟨r₁,r₂,rs,re,high⟩:=armlet sp st wH inside right
  let X:=(L∩(boxAround c (s-1))ᶜ)∩boxAround c t
  let Y:=(H∩(boxAround c (s-1))ᶜ)∩boxAround c t
  have dis:Disjoint X Y:=by
    apply Set.disjoint_left.mpr
    rintro u ⟨⟨⟨i,hi,iu⟩,out⟩,_⟩ ⟨⟨⟨j,hj,ju⟩,_⟩,_⟩
    have ij:=simple.getVert_injOn (hi.2.trans bound) hj.2 (iu.trans ju.symm)
    have ik:i=k:=by have lowBound:i≤k:=hi.2;have upperBound:k≤j:=hj.1;omega
    exact out ((iu.symm.trans ((congrArg p.getVert ik).trans atK)) ▸ inside)
  have colL:X⊆(U∩(boxAround c (s-1))ᶜ)∩boxAround c t:=by
    rintro v ⟨⟨⟨i,_,rfl⟩,out⟩,inT⟩;exact ⟨⟨covered _ (p.getVert_mem_support i),out⟩,inT⟩
  have colR:Y⊆(U∩(boxAround c (s-1))ᶜ)∩boxAround c t:=by
    rintro v ⟨⟨⟨i,_,rfl⟩,out⟩,inT⟩;exact ⟨⟨covered _ (p.getVert_mem_support i),out⟩,inT⟩
  refine ⟨⟨![X,Y],![l₁,r₁],![l₂,r₂],?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact dis
    · exact dis.symm
    · exact (ne rfl).elim
  · intro i;fin_cases i
    · exact colL
    · exact colR
  · intro i;fin_cases i
    · exact ls.le
    · exact rs.le
  · intro i;fin_cases i
    · exact le
    · exact re
  · intro i;fin_cases i
    · exact low
    · exact high

#print axioms two_arms_of_transit
end KiwiLean.R404.Triangular.ArmMenger

/-! Pairwise-disjoint sub-bundles combine without spending multiplicity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal
open scoped Classical

def recut {ι:Type*}{U:ι→Set Site}{x:Site}{r s t:ℕ}(A:ColorArmBundle ι U x r t)
    (rs:r<s)(st:s≤t):ColorArmBundle ι (fun i=>U i∩(boxAround x (s-1))ᶜ) x s t:=by
  have one(i:ι):∃z,latticeDist x z=s ∧ Walk (A.region i∩(boxAround x (s-1))ᶜ) z (A.target i):=by
    apply after_last_inner (by omega) (A.walk i)
    · exact (show latticeDist x (A.source i)≤r from A.starts i).trans (by omega)
    · intro h
      have hh:latticeDist x (A.target i)≤s-1:=h
      rw [A.ends] at hh
      omega
  choose z hz path using one
  refine ⟨fun i=>A.region i∩(boxAround x (s-1))ᶜ,z,A.target,?_,?_,fun i=>(hz i).le,A.ends,path⟩
  · intro i j ne
    exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · intro i y hy
    exact ⟨⟨(A.colored i hy.1).1,hy.2⟩,(A.colored i hy.1).2⟩

theorem closed_pair_bundle {w:Config}{x:Site}{r t:ℕ}(B:TwoClosedArms w x r t):
    Nonempty (ColorArmBundle (Fin 2) (fun _=>{z|w z=false}) x r t):=by
  obtain ⟨U,V,a,b,u,v,sep,hU,hV,ha,hb,hu,hv,haw,hbw⟩:=B
  refine ⟨⟨![U,V],![a,b],![u,v],?_,?_,?_,?_,?_⟩⟩
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact sep
    · exact sep.symm
    · exact (ne rfl).elim
  · intro i;fin_cases i
    · exact hU
    · exact hV
  · intro i;fin_cases i
    · exact ha
    · exact hb
  · intro i;fin_cases i
    · exact hu
    · exact hv
  · intro i;fin_cases i
    · exact haw
    · exact hbw

def annularJoin {ι:Type*}{w:Config}{x:Site}{s t:ℕ}
    (A:ColorArmBundle ι (fun _=>openSites w ∩ (boxAround x (s-1))ᶜ) x s t)
    (B:ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x (s-1))ᶜ) x s t):
    ColorArmBundle (ι⊕Fin 2) (fun i=>pivotalColors w i ∩ (boxAround x (s-1))ᶜ) x s t:=by
  refine ⟨Sum.elim A.region B.region,Sum.elim A.source B.source,Sum.elim A.target B.target,?_,?_,?_,?_,?_⟩
  · rintro (i|i) (j|j) ne
    · exact A.disjoint (fun e=>ne (congrArg Sum.inl e))
    · exact disjoint_left.mpr fun _ wht blk=>Bool.false_ne_true (((B.colored j blk).1.1).symm.trans (A.colored i wht).1.1)
    · exact disjoint_left.mpr fun _ blk wht=>Bool.false_ne_true (((B.colored i blk).1.1).symm.trans (A.colored j wht).1.1)
    · exact B.disjoint (fun e=>ne (congrArg Sum.inr e))
  · rintro (i|i)
    · exact A.colored i
    · exact B.colored i
  · rintro (i|i)
    · exact A.starts i
    · exact B.starts i
  · rintro (i|i)
    · exact A.ends i
    · exact B.ends i
  · rintro (i|i)
    · exact A.walk i
    · exact B.walk i

def dualTransit {U:Fin 2→Set Site}{x:Site}{s t:ℕ}
    (D:Pairwise (Disjoint on U))
    (W:∀i,ColorArmBundle (Fin 2) (fun _=>U i∩(boxAround x (s-1))ᶜ) x s t):
    ColorArmBundle (Fin 4) (fun _=>(⋃i,U i)∩(boxAround x (s-1))ᶜ) x s t:=by
  let e:Fin 4≃Fin 2×Fin 2:=(Fintype.equivOfCardEq (by decide))
  refine ⟨fun j=>(W (e j).1).region (e j).2,fun j=>(W (e j).1).source (e j).2,
    fun j=>(W (e j).1).target (e j).2,?_,?_,fun j=>(W (e j).1).starts _,fun j=>(W (e j).1).ends _,fun j=>(W (e j).1).walk _⟩
  · intro i j ne
    by_cases h:(e i).1=(e j).1
    · have h2:(e i).2≠(e j).2:=fun eq=>ne (e.injective (Prod.ext h eq))
      change Disjoint ((W (e i).1).region (e i).2) ((W (e j).1).region (e j).2)
      rw [h];exact (W (e j).1).disjoint h2
    · exact (D h).mono (fun z hz=>((W (e i).1).colored _ hz).1.1) (fun z hz=>((W (e j).1).colored _ hz).1.1)
  · intro i z hz
    obtain ⟨⟨given,out⟩,inside⟩:=(W (e i).1).colored (e i).2 hz
    exact ⟨⟨mem_iUnion.mpr ⟨_,given⟩,out⟩,inside⟩

#print axioms recut
#print axioms annularJoin
#print axioms dualTransit
end KiwiLean.R404.Triangular.ArmMenger


/-! Remove the single Menger defect without union over its location. For
a ball surrounding the defect, each original disjoint open route must
visit that inner ball, since otherwise it survives in the disconnected
masked lower configuration. Both its halves cross the outer annulus.
This gives four genuine disjoint open arms there, in addition to the two
genuine closed ones. The statement concerns the unmodified site law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

def shellArms (k:ℕ)(w:Config)(x:Site)(s t:ℕ):Prop:=
  Nonempty (ColorArmBundle (Fin k⊕Fin 2) (fun i=>pivotalColors w i ∩ (boxAround x (s-1))ᶜ) x s t)

theorem low_eq_off {c:Site}{t:ℕ}(Z:Finset (Board c t))(x:Board c t)(w:Config){y:Site}
    (xy:y≠x.val)(off:y∉Subtype.val '' (Z:Set (Board c t))):
    (update (kill Z w) x.val false) y =w y:=by simp [kill,Function.update_of_ne xy,off]

theorem outer_four_open {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (O:ColorArmBundle (Fin 2) (fun _=>openSites (update w x.val true)) c 1 T)
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (allZ:Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1))
    (sp:0<s)(st:s≤t)(away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    Nonempty (ColorArmBundle (Fin 4) (fun _=>openSites w ∩ (boxAround x.val (s-1))ᶜ) x.val s t):=by
  let I:=boxAround x.val (s-1)
  have xc:x.val∈I:=by simp [I,boxAround,latticeDist_self]
  have sourceFar(i:Fin 2):O.source i∉boxAround x.val t:=fun hx=>disjoint_left.mp away
    ((show latticeDist x.val (O.source i)≤t from hx).trans (Nat.le_succ t)) (Or.inl (O.starts i))
  have targetFar(i:Fin 2):O.target i∉boxAround x.val t:=fun hx=>disjoint_left.mp away
    ((show latticeDist x.val (O.target i)≤t from hx).trans (Nat.le_succ t)) (Or.inr (O.ends i))
  have arm(i:Fin 2):Nonempty (ColorArmBundle (Fin 2) (fun _=>O.region i∩Iᶜ) x.val s t):=by
    obtain ⟨p,simple,cov⟩:=exists_simple_walk (O.walk i)
    apply two_arms_of_transit sp st p simple cov (sourceFar i) (targetFar i)
    by_contra! h
    apply miss
    refine ⟨O.source i,O.starts i,O.target i,O.ends i,?_⟩
    have chain:Walk (openSites (update (kill Z w) x.val false)∩boxAround c T) (p.getVert 0) (p.getVert p.length):=by
      apply (walk_interval p (Nat.zero_le p.length) le_rfl).mono
      rintro y ⟨j,_,rfl⟩
      have supported:=p.getVert_mem_support j
      have out:p.getVert j∉I:=h (p.getVert j) supported
      have ne:p.getVert j≠x.val:=fun e=>out (by simpa only [e] using xc)
      have uw:=O.colored i (cov _ supported)
      refine ⟨?_,uw.2⟩
      change update (kill Z w) x.val false (p.getVert j)=true
      rw [low_eq_off Z x w ne (fun q=>out (allZ q))]
      simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using uw.1
    simpa only [p.getVert_zero,p.getVert_length] using chain
  let W:=dualTransit O.disjoint (fun i=>(arm i).some)
  refine ⟨{W with colored:=?_}⟩
  intro i y hy
  obtain ⟨⟨insideU,out⟩,fin⟩ := W.colored i hy
  obtain ⟨j,uj⟩:=mem_iUnion.mp insideU
  have ne:y≠x.val:=fun e=>out (by simpa only [e] using xc)
  exact ⟨⟨by simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using (O.colored j uj).1,out⟩,fin⟩

theorem outward_six {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (yes:FourBox (update w x.val true) c T)
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (allZ:Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1))(s3:3≤s)(st:s≤t)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    shellArms 4 w x.val s t:=by
  obtain ⟨⟨O⟩,_⟩:=four_iff_two_pairs.mp yes
  obtain ⟨B⟩:=outer_four_open x Z O miss allZ (by omega) st away
  obtain ⟨S⟩:=closed_pair_bundle (protected_pivot_arms (by omega:2≤t) room away hit miss).2
  let C:=recut S (by omega:2<s) st
  let C':ColorArmBundle (Fin 2) (fun _=>{z|w z=false} ∩ (boxAround x.val (s-1))ᶜ) x.val s t:=by
    refine {C with colored:=?_}
    intro i y hz
    have e:=C.colored i hz
    have ne:y≠x.val:=by
      intro eq;apply e.1.2;rw [eq];simp [boxAround,latticeDist_self]
    refine ⟨⟨?_,e.1.2⟩,e.2⟩
    change w y=false
    exact (low_eq_off Z x w ne (fun h=>e.1.2 (allZ h))).symm.trans e.1.1
  exact ⟨annularJoin B C'⟩

#print axioms outer_four_open
#print axioms outward_six
end KiwiLean.R404.Triangular.ArmMenger

/-! Genuine spatial classification of an unordered four-event pivot. On
every annulus protected from the original two terminals, the single
Menger witness forces an inner 2+2 shell when its site is still outside
the region, and a 4+2 shell once swept into the hole. Thus a dyadic split
needs no union over points at the transition length. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem inward_four {w:Config}{c:Site}{T s t:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (hit:connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val true))
    (miss:¬connects (boxAround c T) (boxAround c 1) {y|latticeDist c y=T} (update (kill Z w) x.val false))
    (defectFar:Disjoint (boxAround x.val t) (Subtype.val '' (Z:Set (Board c T))))
    (s3:3≤s)(st:s≤t)(room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    shellArms 2 w x.val s t:=by
  obtain ⟨⟨L,H,sep⟩,closed⟩:=protected_pivot_arms (by omega:2≤t) room away hit miss
  obtain ⟨Q⟩:=closed_pair_bundle closed
  let A:=recut (white_pair_bundle L H sep) (by omega:1<s) st
  let B:=recut Q (by omega:2<s) st
  let C:=annularJoin A B
  refine ⟨{C with colored:=?_}⟩
  have smooth {y:Site}(h:y∈boxAround x.val t)(out:y∉boxAround x.val (s-1)):
      update (kill Z w) x.val false y=w y:=by
    apply low_eq_off Z x w
    · intro e;apply out;rw [e];simp [boxAround,latticeDist_self]
    · exact fun hz=>disjoint_left.mp defectFar h hz
  rintro (i|i) y h
  · have g:=C.colored (Sum.inl i) h
    exact ⟨⟨(smooth g.2 g.1.2).symm.trans g.1.1,g.1.2⟩,g.2⟩
  · have g:=C.colored (Sum.inr i) h
    exact ⟨⟨(smooth g.2 g.1.2).symm.trans g.1.1,g.1.2⟩,g.2⟩

theorem spatial_classification {w:Config}{c:Site}{T:ℕ}(x:Board c T)
    (yes:FourBox (update w x.val true) c T)(no:¬FourBox (update w x.val false) c T):
    ∃Z:Finset (Board c T),Z.card≤1 ∧ x∉Z ∧ (∀y∈Z,w y.val=true) ∧
      ∀s t:ℕ,3≤s→s≤t→boxAround x.val (t+1)⊆boxAround c T→
        Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T})→
          (Disjoint (boxAround x.val t) (Subtype.val '' (Z:Set (Board c T)))→shellArms 2 w x.val s t) ∧
          (Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val (s-1)→shellArms 4 w x.val s t):=by
  obtain ⟨Z,card,out,occ,hit,miss⟩:=real_pivot_in_one_defect_field x yes no
  exact ⟨Z,card,out,occ,fun s t s3 st room away=>
    ⟨fun far=>inward_four x Z hit miss far s3 st room away,
     fun near=>outward_six x Z yes hit miss near s3 st room away⟩⟩

#print axioms inward_four
#print axioms spatial_classification
end KiwiLean.R404.Triangular.ArmMenger

/-! Product cost of a physical unordered positive four-arm pivot. Only the
scale of its exceptional vertex is summed; no site-count multiplicity. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal MeasureTheory
open scoped Classical ENNReal BigOperators

def phaseEvent (k:ℕ)(x:Site)(s t:ℕ):Set Config:={w|shellArms k w x s t}
def phaseCost (p:Icc (0:ℝ) 1)(k:ℕ)(x:Site)(s t:ℕ):ℝ:=(siteLaw p).real (phaseEvent k x s t)

theorem shell_reads (k:ℕ)(x:Site)(s t:ℕ):
    ReadsSites (boxAround x t∩(boxAround x (s-1))ᶜ) (phaseEvent k x s t):=by
  have move {a b:Config}(h:∀q∈boxAround x t∩(boxAround x (s-1))ᶜ,a q=b q):
      shellArms k a x s t→shellArms k b x s t:=by
    rintro ⟨W⟩
    refine ⟨{W with colored:=?_}⟩
    rintro (i|i) q hq
    · have e:=W.colored (Sum.inl i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
    · have e:=W.colored (Sum.inr i) hq
      exact ⟨⟨(h q ⟨e.2,e.1.2⟩).symm.trans e.1.1,e.1.2⟩,e.2⟩
  intro a b same
  exact ⟨move same,move (fun q hq=>(same q hq).symm)⟩

theorem separate_shells (p:Icc (0:ℝ) 1)(x:Site){k l a b s t:ℕ}(gap:b<s):
    (siteLaw p).real (phaseEvent k x a b∩phaseEvent l x s t)=phaseCost p k x a b * phaseCost p l x s t:=by
  apply measureReal_inter_of_reads p ((finite_boxAround x b).subset inter_subset_left) ((finite_boxAround x t).subset inter_subset_left) _ (shell_reads k x a b) (shell_reads l x s t)
  exact disjoint_left.mpr fun y hy hz=>hz.2 ((show latticeDist x y≤b from hy.1).trans (by omega))

def positiveFlag (c:Site)(T:ℕ)(x:Board c T):Set Config:=
  {w|FourBox (update w x.val true) c T ∧ ¬FourBox (update w x.val false) c T}

theorem scale_only_pivot_price {c:Site}{T t:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)
    (room:boxAround x.val (t+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (t+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {a b:ℕ}(a3:3≤a)(atop:a≤t)(b3:3≤b)(bt:b≤t)
    (J:Finset ℕ)(u v:ℕ→ℕ)
    (windows:∀j∈J,3≤u j ∧ u j<v j ∧ v j≤t)
    (grid:∀d:ℕ,d≤a-1 ∨ b<d ∨ ∃j∈J,u j<d ∧ d≤v j-1):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val a t+phaseCost p 2 x.val 3 b+
      ∑j∈J,phaseCost p 2 x.val 3 (u j)*phaseCost p 4 x.val (v j) t:=by
  let A:=phaseEvent 4 x.val a t
  let B:=phaseEvent 2 x.val 3 b
  let middle(j:ℕ):=phaseEvent 2 x.val 3 (u j)∩phaseEvent 4 x.val (v j) t
  have cap:positiveFlag c T x⊆(A∪B)∪⋃j∈J,middle j:=by
    intro w h
    obtain ⟨Z,card,_,_,fac⟩:=spatial_classification x h.1 h.2
    have low (s r:ℕ)(s3:3≤s)(sr:s≤r)(rt:r≤t):=
      fac s r s3 sr (fun z hz=>room ((show latticeDist x.val z≤r+1 from hz).trans (by omega)))
        (away.mono_left (fun z hz=>(show latticeDist x.val z≤r+1 from hz).trans (by omega)))
    have near {d:ℕ}(h:∀y∈Z,latticeDist x.val y.val≤d):Subtype.val '' (Z:Set (Board c T))⊆boxAround x.val d:=by
      rintro _ ⟨y,hy,rfl⟩;exact h y hy
    have far {d:ℕ}(h:∀y∈Z,d<latticeDist x.val y.val):Disjoint (boxAround x.val d) (Subtype.val '' (Z:Set (Board c T))):=by
      apply disjoint_left.mpr
      rintro _ inc ⟨y,hy,rfl⟩
      exact (not_le_of_gt (h y hy)) inc
    by_cases empty:Z=∅
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (by simp [empty]))))
    obtain ⟨z,mem⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    have same(y:Board c T)(hy:y∈Z):y=z:=Finset.card_le_one.mp card y hy z mem
    rcases grid (latticeDist x.val z.val) with small|large|⟨j,hj,inr,outr⟩
    · exact Or.inl (Or.inl ((low a t a3 atop le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using small))))
    · exact Or.inl (Or.inr ((low 3 b (by decide) b3 bt).1 (far (fun y hy=>by simpa only [same y hy] using large))))
    · obtain ⟨uj,gap,vt⟩:=windows j hj
      exact Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,
        ⟨(low 3 (u j) (by decide) uj (gap.le.trans vt)).1 (far (fun y hy=>by simpa only [same y hy] using inr)),
        (low (v j) t (by omega) vt le_rfl).2 (near (fun y hy=>by simpa only [same y hy] using outr))⟩⟩⟩)
  let μ:=siteLaw p
  apply (measureReal_mono cap (measure_ne_top μ _)).trans
  apply (measureReal_union_le _ _).trans
  have sum:=measureReal_biUnion_finset_le (μ:=μ) J middle
  apply add_le_add (measureReal_union_le A B) (sum.trans_eq ?_)
  exact Finset.sum_congr rfl fun j hj=>separate_shells p x.val (windows j hj).2.1

theorem dyadic_pivot_price {c:Site}{T:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T})):
    (siteLaw p).real (positiveFlag c T x)≤phaseCost p 4 x.val 4 (2^(J+3))+
      phaseCost p 2 x.val 3 (2^(J+2)-1)+
      ∑j∈Finset.Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)*phaseCost p 4 x.val (2^(j+1)) (2^(J+3)):=by
  let pow(k:ℕ):ℕ:=2^k
  have mono {k l:ℕ}(kl:k≤l):pow k≤pow l:=Nat.pow_le_pow_right (by decide:(0:ℕ)<2) kl
  have four:4≤pow (J+2):=mono (show 2≤J+2 by omega)
  have upto:pow (J+2)≤pow (J+3):=mono (by omega)
  apply scale_only_pivot_price x p room away (by decide) (four.trans upto) (by omega) (by omega)
      (Finset.Ico 2 (J+2)) (fun j=>2^j-1) (fun j=>2^(j+1))
  · intro j hj
    obtain ⟨lo,hi⟩:=Finset.mem_Ico.mp hj
    have a4:4≤2^j:=mono lo
    exact ⟨by omega,by rw [pow_succ];omega,mono (by omega)⟩
  · intro d
    by_cases low:d≤4-1
    · exact Or.inl low
    by_cases high:pow (J+2)-1<d
    · exact Or.inr (Or.inl high)
    have dp:d≠0:=by omega
    let j:=Nat.log 2 d
    have jl:2≤j:=(Nat.le_log_iff_pow_le (by decide) dp).mpr (by omega)
    have ju:j<J+2:=(Nat.log_lt_iff_lt_pow (by decide) dp).mpr (by change d<pow (J+2);omega)
    have l:2^j≤d:=Nat.pow_log_le_self _ dp
    have r:d<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) _
    exact Or.inr (Or.inr ⟨j,Finset.mem_Ico.mpr ⟨jl,ju⟩,by omega,by omega⟩)

#print axioms separate_shells
#print axioms dyadic_pivot_price
end KiwiLean.R404.Triangular.ArmMenger

/-! Six local rays need any strictly larger dyadic exponent than four.
The exceptional-site scale sum has then the four-ray cost, not a logarithm. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Finset MeasureTheory Real
open scoped BigOperators ENNReal Classical

theorem dyadic_cost_convolution {A B r b:ℝ}(A0:0≤A)(B0:0≤B)(b0:0≤b)(br:b<r)
    (J:ℕ)(q h:ℕ→ℝ)(nonh:∀j∈Ico 2 (J+2),0≤h j)
    (q4:∀j∈Ico 2 (J+2),q j≤A*r^j)(h6:∀j∈Ico 2 (J+2),h j≤B*b^(J+2-j)):
    ∑j∈Ico 2 (J+2),q j*h j≤A*B*r^(J+3)/(r-b):=by
  let U:=Ico 2 (J+2)
  have r0:=b0.trans br.le
  have cmp:(∑j∈U,q j*h j)≤A*B*(∑j∈U,r^j*b^(J+2-j)):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact (mul_le_mul (q4 j hj) (h6 j hj) (nonh j hj) (mul_nonneg A0 (pow_nonneg r0 _))).trans_eq (by ring)
  apply (le_div_iff₀ (sub_pos.mpr br)).mpr
  calc _≤(A*B*(∑j∈U,r^j*b^(J+2-j)))*(r-b):=mul_le_mul_of_nonneg_right cmp (sub_nonneg.mpr br.le)
       _≤A*B*((∑j∈range (J+3),r^j*b^((J+3)-1-j))*(r-b)):=by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg A0 B0)
          apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr br.le)
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj;exact Finset.mem_range.mpr (by have u: j<J+2:=(Finset.mem_Ico.mp hj).2;omega)
          · intro j _ _;exact mul_nonneg (pow_nonneg r0 _) (pow_nonneg b0 _)
       _=A*B*(r^(J+3)-b^(J+3)):=by rw [geom_sum₂_mul]
       _≤A*B*r^(J+3):=mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg b0 _)) (mul_nonneg A0 B0)

theorem pivot_four_cost_from_six_gap {c:Site}{T:ℕ}(x:Board c T)(p:Icc (0:ℝ) 1)(J:ℕ)
    (room:boxAround x.val (2^(J+3)+1)⊆boxAround c T)
    (away:Disjoint (boxAround x.val (2^(J+3)+1)) (boxAround c 1∪{y|latticeDist c y=T}))
    {A B r b:ℝ}(A0:0≤A)(B0:0≤B)(b0:0≤b)(br:b<r)
    (small:phaseCost p 4 x.val 4 (2^(J+3))≤B*b^(J+1))
    (large:phaseCost p 2 x.val 3 (2^(J+2)-1)≤A*r^(J+2))
    (q4:∀j∈Ico 2 (J+2),phaseCost p 2 x.val 3 (2^j-1)≤A*r^j)
    (h6:∀j∈Ico 2 (J+2),phaseCost p 4 x.val (2^(j+1)) (2^(J+3))≤B*b^(J+2-j)):
    (siteLaw p).real (positiveFlag c T x)≤(B*r+A*r^2+A*B*r^3/(r-b))*r^J:=by
  have conv:=dyadic_cost_convolution A0 B0 b0 br J _ _ (fun _ _=>measureReal_nonneg) q4 h6
  have seed:=small.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 br.le _) B0)
  apply (dyadic_pivot_price x p J room away).trans
  apply (add_le_add (add_le_add seed large) conv).trans_eq
  rw [pow_add r J 1,pow_add r J 2,pow_add r J 3,pow_one]
  ring

#print axioms dyadic_cost_convolution
#print axioms pivot_four_cost_from_six_gap
end KiwiLean.R404.Triangular.ArmMenger