import KiwiLean.R404.Dec23PeriodicClipping
import KiwiLean.R404.Dec23UniformMajorityRings
/-! An actual surrounding ring makes torus-vs-plane connectivity completely
local, even when the cluster is infinite and the periodic path winds around
the entire torus. An open ring reroutes; a closed ring rules out exit.
Both *ends* of a periodic link are lifted separately before rerouting. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set MeasureTheory Pivotal
open scoped ENNReal Classical


theorem rim_of_success {c:Site}{t:ℕ}{w:Config}(h:w∈sameColourRim c t):
    ∃C:AnnularCandidate c t,C.boundary⊆openSites w ∨ Disjoint C.boundary (openSites w):=by
  rcases h with ⟨C,op⟩|⟨C,cl⟩
  · exact ⟨C,Or.inl op⟩
  · refine ⟨C,Or.inr (Set.disjoint_left.mpr ?_)⟩
    intro x hx one
    have zero:=cl x hx
    change w x=true at one
    rw [zero] at one;contradiction

theorem stays_or_hits_rim {c x y:Site}{t:ℕ}(C:AnnularCandidate c t){V:Set Site}
    (inside:x∈C.inside)(path:Walk V x y):
    (y∈C.inside ∧ Walk (V∩boxAround c t) x y) ∨ ∃z∈C.boundary,Walk (V∩boxAround c t) x z:=by
  rcases path.stay_or_first_exit inside with yes|⟨a,b,pre,edge,col,exit⟩
  · exact Or.inl ⟨yes.target_mem.2,yes.mono (inter_subset_inter_right _ C.inside_subset_box)⟩
  · have boundary:=C.val.adjacent_leave_inside pre.target_mem.2 edge exit
    exact Or.inr ⟨b,boundary,(pre.mono (inter_subset_inter_right _ C.inside_subset_box)).tail edge ⟨col,C.boundary_subset_box boundary⟩⟩

theorem reverse_singleton_link {Γ:Type*} [AddCommGroup Γ](π:Site→+Γ)(w:Γ→Bool)(a b:Site)
    (link:projectedConnection π {π a} {π b} w):projectedConnection π {π b} {π a} w:=by
  obtain ⟨x,xe,y,ye,path⟩:=link
  exact ⟨y,ye,x,xe,path.symm⟩

theorem bounded_of_periodic_ring {Γ:Type*} [AddCommGroup Γ](π:Site→+Γ)(w:Γ→Bool){c a b:Site}{t:ℕ}
    (chart:Set.InjOn π (boxAround c t))(ht:20≤t)(a0:a∈boxAround c (t/4))(b0:b∈boxAround c (t/4))
    (link:projectedConnection π {π a} {π b} w)(rim:broadcast π w∈sameColourRim c t):
    Walk (openSites (broadcast π w)∩boxAround c t) a b:=by
  obtain ⟨C,col⟩:=rim_of_success rim
  have ai:=C.inner_box_inside ht a0
  have bi:=C.inner_box_inside ht b0
  obtain ⟨y,ye,path⟩:=lift_link_from_tag π w a {π b} link
  rcases stays_or_hits_rim C ai path with ⟨isin,done⟩|⟨v,hv,toV⟩
  · exact (chart (C.inside_subset_box isin) (C.inside_subset_box bi) ye) ▸ done
  obtain ⟨x,xe,back⟩:=lift_link_from_tag π w b {π a} (reverse_singleton_link π w a b link)
  rcases stays_or_hits_rim C bi back with ⟨isin,done⟩|⟨z,hz,toZ⟩
  · exact (chart (C.inside_subset_box isin) (C.inside_subset_box ai) xe) ▸ done.symm
  rcases col with all|none
  · have cross:Walk (openSites (broadcast π w)∩boxAround c t) v z:=
      (C.val.walk_vertices hv hz).mono (subset_inter all C.boundary_subset_box)
    exact (toV.trans cross).trans toZ.symm
  · exact (Set.disjoint_left.mp none hv toV.target_mem.1).elim

theorem ring_seals_both_models {Γ ι:Type*} [AddCommGroup Γ](π:Site→+Γ)(u:ι→Site)(z:ι){c:Site}{t N:ℕ}
    (chart:Set.InjOn π (boxAround c N))(ht:20≤t)(tN:t≤N)(marks:∀i,u i∈boxAround c (t/4)):
    (∀w∈planeRoot (u z) u,w∈sameColourRim c t→w∈boundedRoot (boxAround c N) (u z) u) ∧
    (∀w∈periodicRoot π (u z) u,broadcast π w∈sameColourRim c t→broadcast π w∈boundedRoot (boxAround c N) (u z) u):=by
  have sub:boxAround c t⊆boxAround c N:=fun x h=>(show latticeDist c x≤t from h).trans tN
  constructor
  · intro w root rim i
    let eqv:=AddMonoidHom.id Site
    have iso:Set.InjOn eqv (boxAround c t):=fun _ _ _ _ h=>h
    have linking:projectedConnection eqv {eqv (u z)} {eqv (u i)} w:=⟨u z,rfl,u i,rfl,root i⟩
    exact (bounded_of_periodic_ring eqv w iso ht (marks z) (marks i) linking rim).mono (inter_subset_inter_right _ sub)
  · intro w root rim i
    exact (bounded_of_periodic_ring π w (chart.mono sub) ht (marks z) (marks i) (root i) rim).mono (inter_subset_inter_right _ sub)

#print axioms bounded_of_periodic_ring
#print axioms ring_seals_both_models
end KiwiLean.R404.Triangular.PeriodicPlateau