import KiwiLean.R404.Dec25CorridorPolygonPrice

/-! Endpoint costs and side costs must be selected independently. First
choose a macroscopic endpoint collar from the one-arm estimate, *then*
make the per-unit-length half-plane three-arm price small relative to
that collar. The assertion with just one common tolerance is insufficient.
Use the known polygon estimate on two parts of the very same event,
with dummy scales only for genuinely EMPTY families of tests. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set MeasureTheory Shore
open KiwiLean.R398.Arm (critical)
open scoped Classical

theorem independent_wall_budget {β:ℝ}(bp:0 < β):
    ∃ M:ℕ,1≤M ∧ ∀{ε:ℝ},0 < ε→∃ K N:ℕ,1≤K ∧ 1≤N ∧
     ∀ {r t v H:ℕ}(F:Finset PatchFace)(C:Finset Site){J:Type}
       (D P B A:J→Set Site)(color:J→Bool)(faces:J→Finset PatchFace)(vertices:J→Finset Site),
      (∀j,faces j⊆F) → (∀j,vertices j⊆C) →
      N≤r → K*(r+1)<t → 20≤v → M*v≤H → (∀j,B j⊆A j) →
      (∀j,∀x∈A j,x∈D j→x∈B j ∨ (∃c∈vertices j,x∈boxAround c v) ∨
       ∃f∈faces j,f.o x∈boxAround f.c r ∧ f.o x∈upperHalf f.c) →
      (∀j,∀f∈faces j,∀z∈boxAround f.c (t+2),z∈upperHalf f.c → f.o z∈D j) →
      (∀j,∀f∈faces j,∀z∈boxAround f.c (t+2),z.2=f.c.2 → f.o z∈B j) →
      (∀j,∀f∈faces j,∀a∈P j,f.o a∉boxAround f.c (t+2)) →
      (∀j,∀c∈vertices j,Disjoint (P j) (boxAround c H)) →
      (siteLaw critical).real {u | ∃j,
       ¬(across (D j∩{z|u z=color j}) (P j) (A j) ↔ across (D j∩{z|u z=color j}) (P j) (B j))}
      ≤ F.card*(ε*(r+1:ℕ)/t)+C.card*β:=by
  obtain ⟨kd,nd,M,_,_,mp,corner⟩:=polygon_panel_price bp
  refine ⟨M,mp,fun {ε} ep=>?_⟩
  obtain ⟨K,N,md,kp,np,_,wall⟩:=polygon_panel_price ep
  refine ⟨K,N,kp,np,?_⟩
  intro r t v H F C J D P B A color faces vertices ff cc nr width v0 ends sub cover domain bank far farv
  let AC:=fun j=>B j∪{x|x∈A j ∧ ∃c∈vertices j,x∈boxAround c v}
  let AF:=fun j=>B j∪{x|x∈A j ∧ ∃f∈faces j,f.o x∈boxAround f.c r ∧ f.o x∈upperHalf f.c}
  let W:=fun (j:J)(u:Config)=>D j∩{z|u z=color j}
  let error:=fun (T:J→Set Site)=>{u:Config|∃j,¬(across (W j u) (P j) (T j) ↔ across (W j u) (P j) (B j))}
  have choosePart:error A⊆error AF∪error AC:=by
    rintro u ⟨j,notEq⟩
    by_contra outside
    have canF:across (W j u) (P j) (AF j) → across (W j u) (P j) (B j):=by
      intro crossing
      by_contra miss
      exact outside (.inl ⟨j,fun hh=>miss (hh.mp crossing)⟩)
    have canC:across (W j u) (P j) (AC j) → across (W j u) (P j) (B j):=by
      intro crossing
      by_contra miss
      exact outside (.inr ⟨j,fun hh=>miss (hh.mp crossing)⟩)
    apply notEq
    constructor
    · rintro ⟨a,pa,z,az,w⟩
      rcases cover j z az w.target_mem.1 with bz|hit|hit
      · exact ⟨a,pa,z,bz,w⟩
      · exact canC ⟨a,pa,z,.inr ⟨az,hit⟩,w⟩
      exact canF ⟨a,pa,z,.inr ⟨az,hit⟩,w⟩
    rintro ⟨a,pa,z,bz,w⟩
    exact ⟨a,pa,z,sub j bz,w⟩
  have hc:=corner (r:=nd) (t:=kd*(nd+1)+1) (v:=v) (H:=H) ∅ C D P B AC color
    (fun _=>∅) vertices (fun _=>Finset.empty_subset _) cc (le_refl _) (by omega) v0 ends
    (fun _=>subset_union_left)
    (fun j x h _=>h.elim Or.inl (fun e=>Or.inr (Or.inl e.2)))
    (fun _ _ h=>(Finset.notMem_empty _ h).elim) (fun _ _ h=>(Finset.notMem_empty _ h).elim)
    (fun _ _ h=>(Finset.notMem_empty _ h).elim) farv
  have hf:=wall (r:=r) (t:=t) (v:=20) (H:=md*20) F ∅ D P B AF color
    faces (fun _=>∅) ff (fun _=>Finset.empty_subset _) nr width (le_refl _) (le_refl _)
    (fun _=>subset_union_left)
    (fun j x h _=>h.elim Or.inl (fun e=>Or.inr (Or.inr e.2)))
    domain bank far (fun _ _ h=>(Finset.notMem_empty _ h).elim)
  have pay: (siteLaw critical).real (error A)≤(siteLaw critical).real (error AF)+(siteLaw critical).real (error AC):=
    (measureReal_mono choosePart).trans (measureReal_union_le ..)
  apply pay.trans
  simpa only [Finset.card_empty,Nat.cast_zero,zero_mul,zero_add,add_zero] using add_le_add hf hc

#print axioms independent_wall_budget
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
