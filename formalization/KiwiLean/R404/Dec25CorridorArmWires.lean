import KiwiLean.R404.Dec25CorridorOrderedArms
import KiwiLean.R404.DiskWires
import KiwiLean.R404.GateAlternation

/-! Any four arms alternating in the literal inner rhombus ordering can
be extended through the completely free core to the four central spokes.
The outer target is arbitrary, so no hypothesis about exterior topology
is hidden here. The excluded 100 lattice steps at the four corners are
microscopic (an ordinary one-arm error). -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Clock Nolin.Gates Switch.Square
open scoped Classical

private theorem calibrate {s:ℕ}{x:Fin 4→Site}{σ:Equiv.Perm (Fin 4)}{V:Fin 4→Set Site}
    (far:2≤s+1)(rim:∀i,latticeDist 0 (x i)=s+1)
    (ord:StrictMono (fun i=>Nolin.rimKey (s+1) (x i)))
    (apart:Pairwise fun i j=>Disjoint (V i) (V j))
    (near:∀i,V i⊆insert (x (σ i)) (boxAround 0 s))
    (nz:∀i,(0:Site)∉V i)
    (path:∀i,Walk (V i) (entry fourSix i) (x (σ i))) (want:Bool) :
    ∃b:Bool,∀i,parityColor b i=parityColor want (σ i) := by
  obtain ⟨aux,paint⟩:=paint_parts V apart true
  let A:Threads aux {q|latticeDist 0 q=s+1}:=
    ⟨Fin.castLE fourSix,fun _ _ h=>h,true,V,apart,fun i q h=>⟨fun e=>nz i (e ▸ h),paint i q h⟩,
      fun i=>⟨x (σ i),rim _,path i⟩⟩
  apply eventual_spoke_phase ord _ want
  have land (i:Fin 4):Walk (V i ∩ insert (x (σ i)) (boxAround 0 (s+1-1)))
      (entry fourSix i) (x (σ i)):=by
    apply (path i).mono
    intro q h
    exact ⟨h,by simpa only [Nat.add_sub_cancel] using near i h⟩
  exact sorted_alternating far A (x ∘ σ) (fun i=>rim _) land

theorem ordered_free_fill {s:ℕ}{T:Set Site}{u:Config}(A:InnerOrdered s T u)
    (corners:∀i,min (A.start i).1.natAbs (A.start i).2.natAbs+100<s+1):
    u∈freeHole s T := by
  have xin:Function.Injective A.start:=fun _ _ h=>A.order.injective (congrArg (Nolin.rimKey (s+1)) h)
  obtain ⟨σ,V,a,apart,sub,walk,link⟩:=pins A.start xin A.rim corners
  have outside (i:Fin 4):A.start i∉boxAround 0 s:=by
    intro h
    have h' : latticeDist 0 (A.start i)≤s := h
    rw [A.rim i] at h'
    omega
  have inV (i:Fin 4):V i ⊆ boxAround 0 s :=fun _ h=>by
    simpa only [Nat.add_sub_cancel] using (sub i h).1
  let W i := insert (A.start (σ i)) (V i)
  have apr:Pairwise fun i j=>Disjoint (W i) (W j):=by
    intro i j ne
    apply disjoint_left.mpr
    rintro q (e|hi) (f|hj)
    · exact ne (σ.injective (xin (e.symm.trans f)))
    · exact outside (σ i) (e ▸ inV j hj)
    · exact outside (σ j) (f ▸ inV i hi)
    · exact disjoint_left.mp (apart ne) hi hj
  have tail' (i:Fin 4):Walk (W i) (entry fourSix i) (A.start (σ i)):=
    ((walk i).mono (subset_insert _ _)).tail (link i) (mem_insert ..)
  have root:(0:Site)∈boxAround 0 s:=by simp [boxAround,latticeDist_self]
  have two:2≤s+1:=by have h:=corners 0;omega
  obtain ⟨b,phase⟩:=calibrate two A.rim A.order apr (fun i=>insert_subset_insert (inV i))
    (fun i h=>by rcases h with e|h;exact outside (σ i) (e ▸ root);exact (sub i h).2 rfl) tail' A.phase
  obtain ⟨v,col⟩:=paint_parts V apart b
  let full:Config:=fun q=>if q∈boxAround 0 s then v q else u q
  let L i:=V i∪A.trace (σ i)
  have mix (i j:Fin 4):Disjoint (V i) (A.trace j):=
    disjoint_left.mpr (fun _ z w=>(A.color j _ w).1 (inV i z))
  have d:Pairwise fun i j=>Disjoint (L i) (L j):=by
    intro i j n
    simpa only [L,disjoint_union_left,disjoint_union_right] using
      And.intro (And.intro (apart n) (mix j (σ i)).symm) (And.intro (mix i (σ j)) (A.off (σ.injective.ne n)))
  refine ⟨full,fun _ e=>(ite_eq_right e).symm,⟨⟨Fin.castLE fourSix,fun _ _ h=>h,b,L,d,?_,?_⟩⟩⟩
  · intro i q h
    rcases h with h|h
    · exact ⟨fun e=>(sub i h).2 e,(ite_eq_left (inV i h)).trans (col i q h)⟩
    · obtain ⟨out,c⟩:=A.color (σ i) q h
      exact ⟨fun e=>out (e.symm ▸ root),(ite_eq_right out).trans (c.trans (phase i).symm)⟩
  · intro i
    obtain ⟨z,ht,hz⟩:=A.walk (σ i)
    exact ⟨z,ht,(((walk i).mono subset_union_left).tail (link i) (Or.inr hz.1)).trans
      (hz.mono subset_union_right)⟩

#print axioms ordered_free_fill
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

