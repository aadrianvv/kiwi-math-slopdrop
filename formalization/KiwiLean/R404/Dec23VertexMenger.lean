import KiwiLean.R404.Dec23VertexHall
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