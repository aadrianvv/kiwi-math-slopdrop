import KiwiLean.R404.Dec25CorridorCornerTails
import KiwiLean.R404.Dec25CorridorExactShoulder
import KiwiLean.R398.CrosscutWalkScan

/-! Literal nearest-neighbour hex-face annular arms.  The coloured simple
paths lie wholly *in* the annulus.  The required two boundary edges have
no colour requirements on the adjacent cells outside the annulus.
Alternation is in cyclic order on the four sides of the physical inner
rhombus, not merely two red and two blue or a crossing probability. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set MeasureTheory Clock RimRead
open KiwiLean.R398.Arm (critical)
open scoped Classical

structure ContactArms (s:ℕ)(O:Set Site)(u:Config) where
  phase : Bool
  start : Fin 4 → Site
  stop : Fin 4 → Site
  inner : ∀j,∃q∈boxAround 0 s,adjacent (start j) q
  outer : ∀j,∃q∉O,adjacent (stop j) q
  cyclic : StrictMono (fun j=>Nolin.rimKey (s+1) (start j))
  path : ∀j,latticeWalkGraph.Walk (start j) (stop j)
  simple : ∀j,(path j).IsPath
  apart : Pairwise fun i j=>Disjoint {z:Site|z∈(path i).support} {z:Site|z∈(path j).support}
  covered : ∀j z,z∈(path j).support → z∈O ∧ z∉boxAround 0 s ∧ u z=parityColor phase j

def literalAnnulus (O:Set Site)(s:ℕ):Set Config:={u|Nonempty (ContactArms s O u)}

private theorem rim_touch {s:ℕ}{x:Site}(rad:latticeDist 0 x=s+1)
    (miss:min x.1.natAbs x.2.natAbs+100<s+1):
    ∃v∈boxAround 0 s,adjacent x v:=by
  let B:=Rect.box 0 s
  have bx:(B).sites=boxAround 0 s:=Rect.box_sites .. 
  have nx:B.xlo≤B.xhi:=by simp [B,Rect.box]
  have ny:B.ylo≤B.yhi:=by simp [B,Rect.box]
  have hit:x∈B.outsideSides:=by
    simp [latticeDist,siteRadius] at rad
    simp [B,Rect.outsideSides,Rect.box]
    omega
  rw [←exact_paint_shoulder B nx ny,bx] at hit
  exact hit.1

private theorem physical_path {V:Set Site}{x y:Site}(w:Walk V x y):
    ∃p:latticeWalkGraph.Walk x y,p.IsPath ∧ ∀q∈p.support,q∈V:=by
  obtain ⟨p,hp⟩:=LatticeWalkGraph.walk_with_support w
  exact ⟨p.bypass,p.bypass_isPath,fun z hz=>hp z (p.support_bypass_subset_support hz)⟩

theorem path_on_support {u v:Site}(p:latticeWalkGraph.Walk u v):Walk {x:Site|x∈p.support} u v:=by
  induction p with
  | nil => exact Walk.refl (by simp)
  | @cons a b c edge q ih =>
    have p₁:Walk {x:Site|x∈(SimpleGraph.Walk.cons edge q).support} a b :=
      (Walk.refl (by simp)).tail edge (by simp [q.start_mem_support])
    exact p₁.trans (ih.mono (by intro x h; exact List.mem_cons_of_mem _ h))

theorem ordered_to_faces {O:Set Site}{R:ℝ}{s:ℕ}{u:Config}
    (inner:∀x,latticeDist 0 x=s+1→x∈O)(far:∀x∈O,euclideanRadius x<R)
    (A:InnerOrdered s {q|R≤euclideanRadius q} u)
    (clean:∀i,min (A.start i).1.natAbs (A.start i).2.natAbs+100<s+1):u∈literalAnnulus O s:=by
  have cut(i:Fin 4):∃t:Site,(∃o∉O,adjacent t o) ∧ Walk (A.trace i∩O) (A.start i) t:=by
    obtain ⟨b,hb,path⟩:=A.walk i
    have low:=inner _ (A.rim i)
    rcases path.stay_or_first_exit low with yes|⟨t,o,w,edge,_,out⟩
    · exact ((show R≤euclideanRadius b from hb).not_gt (far _ yes.target_mem.2)).elim
    · exact ⟨t,⟨o,out,edge⟩,w⟩
  choose t outer walk using cut
  choose p simple support using fun i=>physical_path (walk i)
  refine ⟨⟨A.phase,A.start,t,fun i=>rim_touch (A.rim i) (clean i),outer,A.order,p,simple,?_,?_⟩⟩
  · intro i j ne
    exact disjoint_left.mpr fun x xi xj=>disjoint_left.mp (A.off ne) (support i x xi).1 (support j x xj).1
  · intro i q h
    exact ⟨(support i q h).2,A.color i q (support i q h).1⟩

theorem faces_to_ordered {O:Set Site}{r:ℝ}{s:ℕ}(fill:∀x,euclideanRadius x<r→x∈O):
    literalAnnulus O s⊆orderedDisk (r-1) s:=by
  rintro u ⟨A⟩
  let V:=fun i=>{q:Site|q∈(A.path i).support}
  have bound(i):latticeDist 0 (A.start i)=s+1:=by
    obtain ⟨z,hz,step⟩:=A.inner i
    have low:¬latticeDist 0 (A.start i)≤s:=(A.covered i _ (A.path i).start_mem_support).2.1
    have up:=(latticeDist_triangle 0 z (A.start i)).trans
      (Nat.add_le_add (show latticeDist 0 z≤s from hz) (adjacent_latticeDist_le_one (adjacent_symm step)))
    omega
  refine ⟨⟨A.phase,A.start,bound,A.cyclic,V,A.apart,fun i q h=>(A.covered i q h).2,?_⟩⟩
  intro i
  obtain ⟨o,no,step⟩:=A.outer i
  have far:r≤euclideanRadius o:=le_of_not_gt (fun h=>no (fill o h))
  exact ⟨A.stop i,show r-1≤euclideanRadius (A.stop i) by linarith only [far,adjacent_euclideanRadius_le step],
    path_on_support _⟩

theorem physical_face_squeeze {ε:ℝ}(ep:0<ε):
    ∃B:ℕ,1≤B ∧ ∀{R r:ℝ}{s:ℕ}{O:Set Site},2*((s:ℝ)+2+B)<R →
      (∀x,latticeDist 0 x=s+1→x∈O) → (∀x∈O,euclideanRadius x<R) → (∀x,euclideanRadius x<r→x∈O) →
      ∃E:Set Config,MeasurableSet E ∧ (siteLaw critical).real E≤ε ∧
        orderedDisk R s⊆literalAnnulus O s∪E ∧ literalAnnulus O s⊆orderedDisk (r-1) s:=by
  obtain ⟨B,hB,price⟩:=microscopic_corner_tails ep
  refine ⟨B,hB,fun {_ _ _ O} wide inner far fill=>?_⟩
  obtain ⟨E,m,small,h⟩:=price wide
  refine ⟨E,m,small,?_,faces_to_ordered fill⟩
  rintro u ⟨A⟩
  by_cases hit:u∈E
  · exact Or.inr hit
  exact Or.inl (ordered_to_faces inner far A (h u A hit))

#print axioms ordered_to_faces
#print axioms faces_to_ordered
#print axioms physical_face_squeeze
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
end

