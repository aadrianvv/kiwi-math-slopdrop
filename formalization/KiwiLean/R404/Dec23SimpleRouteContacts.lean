import KiwiLean.R404.Dec23AnnularExactDefects
/-! An arbitrary successful simple realization must hit the pivot cut
exactly once per arm, with different cut vertices on different arms.
We retain this for the actual simple lattice walks to avoid overcounting
the choices of a deleting set or its position. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Function Pivotal RectPivotal GPSLocal
open scoped Classical

theorem region_match {V:Type*}{k:ℕ}(C:Finset V)(S:Fin k→Set V)(dis:Pairwise (Disjoint on S))
    (meet:∀i,∃y:↥C,y.val∈S i)(small:C.card≤k):
    ∃e:Fin k≃↥C,∀i(y:↥C),y.val∈S i ↔ e i=y:=by
  choose h good using meet
  have inj:Injective h:=by
    intro i j eq
    by_contra diff
    exact disjoint_left.mp (dis diff) (good i) (by rw [eq];exact good j)
  have size:Fintype.card (Fin k)=Fintype.card ↥C:=by
    apply le_antisymm (Fintype.card_le_of_injective h inj)
    simpa only [Fintype.card_fin,Fintype.card_coe] using small
  let e:=Equiv.ofBijective h ((Fintype.bijective_iff_injective_and_card h).mpr ⟨inj,size⟩)
  refine ⟨e,?_⟩
  intro i y
  constructor
  · intro yh
    obtain ⟨j,rfl⟩:=e.surjective y
    by_contra diff
    exact disjoint_left.mp (dis (fun eq=>diff (congrArg e eq))) yh (good j)
  · rintro rfl;exact good i

def contacts {c:Site}{T:ℕ}(x:Board c T)(Z:Finset (Board c T)):Finset Site:=
  insert x.val (Z.image Subtype.val)

theorem simple_route_contacts {w:Config}{c:Site}{k r T:ℕ}(x:Board c T)(Z:Finset (Board c T))
    (count:Z.card+1=k)
    (miss:¬connects (boxAround c T∩(boxAround c (r-1))ᶜ) (boxAround c r) {y|latticeDist c y=T}
      (update (kill Z w) x.val false))
    (O:ColorArmBundle (Fin k) (fun _=>openSites (update w x.val true)∩(boxAround c (r-1))ᶜ) c r T)
    (P:∀i,latticeWalkGraph.Walk (O.source i) (O.target i))
    (cover:∀i v,v∈(P i).support→v∈O.region i):
    ∃e:Fin k≃↥(contacts x Z),∀i(y:↥(contacts x Z)),y.val∈(P i).support ↔ e i=y:=by
  let C:=contacts x Z
  let S(i:Fin k):Set Site:={v|v∈(P i).support}
  have dis:Pairwise (Disjoint on S):=fun _ _ ne=>(O.disjoint ne).mono (cover _) (cover _)
  have size:C.card≤k:=(Finset.card_insert_le _ _).trans (by have b:=Finset.card_image_le (s:=Z) (f:=Subtype.val);omega)
  apply region_match C S dis _ size
  intro i
  by_contra! no
  apply miss
  refine ⟨O.source i,O.starts i,O.target i,O.ends i,?_⟩
  have actual(z:Site)(hz:z∈(P i).support):z∈openSites (update (kill Z w) x.val false)∩
      (boxAround c T∩(boxAround c (r-1))ᶜ):=by
    have off:z∉C:=fun h=>no ⟨z,h⟩ hz
    have ne:z≠x.val:=fun e=>off (e ▸ Finset.mem_insert_self _ _)
    have nz:z∉Subtype.val '' (Z:Set (Board c T)):=by
      rintro ⟨a,ma,rfl⟩
      exact off (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,ma,rfl⟩))
    obtain ⟨⟨white,hole⟩,board⟩:=O.colored i (cover i z hz)
    refine ⟨?_,board,hole⟩
    change update (kill Z w) x.val false z=true
    rw [low_eq_off Z x w ne nz]
    simpa only [openSites,mem_ofPred_eq,Function.update_of_ne ne] using white
  have lifted:Walk (openSites (update (kill Z w) x.val false)∩(boxAround c T∩(boxAround c (r-1))ᶜ))
      ((P i).getVert 0) ((P i).getVert (P i).length):=by
    apply (walk_interval (P i) (Nat.zero_le _) le_rfl).mono
    rintro z ⟨j,_,rfl⟩
    exact actual _ ((P i).getVert_mem_support j)
  simpa only [SimpleGraph.Walk.getVert_zero,SimpleGraph.Walk.getVert_length] using lifted

#print axioms region_match
#print axioms simple_route_contacts
end KiwiLean.R404.Triangular.ArmMenger