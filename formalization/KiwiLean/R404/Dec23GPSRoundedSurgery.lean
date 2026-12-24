import KiwiLean.R404.Dec23GPSMultiSwitch
import KiwiLean.R404.Dec23GPSNetworkSyntax

/-! No punctured random domain is a required continuum observable.
While all fired switches have a common color, every intermediate footprint
between an inner and an outer surgical ball gives exactly the original
connectivity, also when the desired color is being *removed*. Thus one can
round to finitely many fixed masks and observe ordinary critical clusters
in deterministic perforated domains on the negative side. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSNetwork

def stain (F:Finset Site) (D:Set Site) (u:Config) (color b:Bool) (halo:Site→Set Site):Set Site :=
  {z|z∈D ∧ if ∃i∈F,z∈halo i then color=b else u z=b}

private theorem all_stain (F:Finset Site) (D:Set Site) (r:ℕ) (u:Config) (color b:Bool):
    coloured F F r D u (fun _=>color) b=stain F D u color b (fun i=>boxAround i r):=by
  ext z
  have E (i:Site) (hi:i∈F):z∈footprint F r i ↔ z∈boxAround i r:=by simp [footprint,hi]
  by_cases occupied:∃i∈F,z∈boxAround i r
  · obtain ⟨i,hi,zi⟩:=occupied
    have H:∃k∈F,z∈boxAround k r:=⟨i,hi,zi⟩
    simp only [coloured,stain,mem_ofPred_eq,ite_eq_left H]
    exact and_congr_right (fun _=>⟨fun h=>h.elim (fun h'=>(h'.2 i hi ((E i hi).mpr zi)).elim)
      (fun ⟨_,_,_,c⟩=>c),fun c=>Or.inr ⟨i,hi,(E i hi).mpr zi,c⟩⟩)
  · have H:∀i∈F,z∉footprint F r i:=fun i hi hz=>occupied ⟨i,hi,(E i hi).mp hz⟩
    simp only [coloured,stain,mem_ofPred_eq,ite_eq_right occupied]
    exact and_congr_right (fun _=>⟨fun h=>h.elim And.left (fun ⟨i,hi,hz,_⟩=>(H i hi hz).elim),fun c=>Or.inl ⟨c,H⟩⟩)

private theorem nest {F:Finset Site} {D:Set Site} {u:Config} {color b:Bool} {P Q:Site→Set Site}
    (pq:∀i∈F,P i⊆Q i):
    (color=b → stain F D u color b P⊆stain F D u color b Q) ∧
    (color≠b → stain F D u color b Q⊆stain F D u color b P):=by
  have grow (z:Site): (∃i∈F,z∈P i)→∃j∈F,z∈Q j:=fun ⟨i,hi,hz⟩=>⟨i,hi,pq i hi hz⟩
  constructor
  · rintro eq z ⟨zd,h⟩;refine ⟨zd,?_⟩
    by_cases q:∃i∈F,z∈Q i
    · simpa only [ite_eq_left q] using eq
    · simpa only [ite_eq_right q,ite_eq_right (fun p=>q (grow z p))] using h
  · rintro ne z ⟨zd,h⟩;refine ⟨zd,?_⟩
    by_cases q:∃i∈F,z∈Q i
    · exact (ne (by simpa only [ite_eq_left q] using h)).elim
    · simpa only [ite_eq_right q,ite_eq_right (fun p=>q (grow z p))] using h

/-- Only the two original ordinary five-arm tests protect the whole sandwich;
marks need not be deterministically located or indexed across meshes. -/
theorem rounded_point_cloud (F:Finset Site) {r s t:ℕ} (rs:r≤s) (wide:s+1+1<t)
    (D:Set Site) (u:Config) (color b:Bool) (halo:Site→Set Site) {x y:Site}
    (lower:∀i∈F,boxAround i r⊆halo i) (upper:∀i∈F,halo i⊆boxAround i s)
    (room:∀i∈F,boxAround i t⊆D)
    (space:∀i∈F,∀j∈F,i≠j→Disjoint (boxAround i t) (boxAround j s))
    (away:∀i∈F,t≤latticeDist i x ∧ t≤latticeDist i y)
    (armed:∀i∈F,physicalArms i t u)
    (safe:∀k∈({r,s}:Finset ℕ),∀i∈F,¬∃w:Nolin.MixedWord 5,shiftConfig i u∈Nolin.relaxedEvent w (k+1) t):
    Walk (coloured F ∅ r D u (fun _=>color) b) x y ↔ Walk (stain F D u color b halo) x y:=by
  have same (k:ℕ) (hk:k∈({r,s}:Finset ℕ)) (ks:k≤s):
      Walk (coloured F ∅ r D u (fun _=>color) b) x y ↔
      Walk (stain F D u color b (fun i=>boxAround i k)) x y:=by
    have down (i:Site):boxAround i k⊆boxAround i s:=fun z h=>(show latticeDist i z≤k from h).trans ks
    have src:coloured F ∅ r D u (fun _=>color) b=coloured F ∅ k D u (fun _=>color) b:=by simp [coloured,footprint]
    rw [src,←all_stain F D k u color b]
    exact point_cloud_iff_disks F (by omega) D u _ b room
      (fun i hi j hj ne=>(space i hi j hj ne).mono_right (down j)) away armed (safe k hk)
  have L:=same r (by simp) rs
  have U:=same s (by simp) le_rfl
  have left:=nest (D:=D) (u:=u) (color:=color) (b:=b) lower
  have right:=nest (D:=D) (u:=u) (color:=color) (b:=b) upper
  by_cases h:color=b
  · exact ⟨fun W=>(L.mp W).mono (left.1 h),fun W=>U.mpr (W.mono (right.1 h))⟩
  · exact ⟨fun W=>(U.mp W).mono (right.2 h),fun W=>L.mpr (W.mono (left.2 h))⟩

/-- This equality is exactly removal, not a merging assertion for the
old clusters. The mask is indexed by the set of occupied *grid cells*. -/
theorem perforated_state {J:Type*} [DecidableEq J] (F:Finset Site) (D:Set Site) (u:Config)
    (color b:Bool) (ne:color≠b) (tag:Site→J) (mask:J→Set Site):
    stain F D u color b (fun i=>mask (tag i))=
      {z|z∈D ∧ u z=b} \ {z|∃j∈F.image tag,z∈mask j}:=by
  ext z
  have E:(∃j∈F.image tag,z∈mask j) ↔ ∃i∈F,z∈mask (tag i):=by simp
  change (_ ∧ _) ↔ (_ ∧ _) ∧ ¬(∃j∈F.image tag,z∈mask j)
  rw [E]
  by_cases h:∃i∈F,z∈mask (tag i) <;> simp [h,ne]

#print axioms rounded_point_cloud
#print axioms perforated_state
end KiwiLean.R404.Triangular.GPSLocal
