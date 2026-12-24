import KiwiLean.R404.Dec23GPSAnnularDiameter
import KiwiLean.R404.Dec23GPSProtectedTerminals

/-! Annular anchoring of a literal common-component (ordinary disk or box)
probe. Passing from a small tagged aperture to its surrounding circuit
costs nothing: a single connected witness reaching another tag must cross
that same circuit. There is no sum over representatives or circuits. -/
noncomputable section
open Real Set
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSNetwork.Overlap

private theorem hit_rim {C:LatticeCycle} {c:Site} {U:Set Site} {x y:Site}
    (h:Walk U x y) (hx:x∈C.inside c) (hy:y∉C.inside c):
    ∃z∈C.vertices,Walk U x z:=by
  obtain ⟨mx,path⟩:=h
  induction path with
  | refl=>exact (hy hx).elim
  | @tail a b walk edge ih=>
    by_cases inA:a∈C.inside c
    · exact ⟨b,C.adjacent_leave_inside inA edge.1 hy,⟨mx,walk.tail edge⟩⟩
    · exact ih inA

theorem anchors {I:Type*} {c:I→Site} {k:I→ℕ} (C:∀i,AnnularCandidate (c i) (k i))
    {small:I→Set Site} (within:∀i,small i⊆(C i).inside)
    (apart:∀i,∃j,Disjoint (small j) (C i).inside) {U:Set Site} (yes:common U small):
    common U (fun i=>(C i).boundary):=by
  obtain ⟨x,mx,rows⟩:=yes
  refine ⟨x,mx,?_⟩;intro i
  obtain ⟨j,dis⟩:=apart i
  obtain ⟨a,ma,xa⟩:=rows i;obtain ⟨b,mb,xb⟩:=rows j
  obtain ⟨v,mv,av⟩:=hit_rim (xa.symm.trans xb) (within i ma) (Set.disjoint_left.mp dis mb)
  exact ⟨v,mv,xa.trans av⟩

theorem looser_targets {I:Type*} {U:Set Site} {A B:I→Set Site} (inc:∀i,A i⊆B i)
    (yes:common U A):common U B:=by
  obtain ⟨x,mx,rows⟩:=yes;refine ⟨x,mx,?_⟩;intro i
  obtain ⟨z,mz,xz⟩:=rows i;exact ⟨z,inc i mz,xz⟩

theorem circuit_protected {n:ℕ} (i0:Fin n) (W:Finset Site) (D:Set Site) (t:ℕ)
    (ht:2≤t) (frame:∀z∈W,boxAround z (t+1)⊆D) (wd:(W:Set Site)⊆D)
    {c:Fin n→Site} {k:Fin n→ℕ} (C:∀i,AnnularCandidate (c i) (k i))
    (deep:∀i,20≤k i ∧ 4*(t+1)<k i/4) {small big:Fin n→Set Site}
    (within:∀i,small i⊆(C i).inside) (apart:∀i,∃j,Disjoint (small j) (C i).inside)
    (contains:∀i,(C i).boundary⊆big i)
    (x y:Config) (op:∀i,(C i).boundary⊆(openSites x∩openSites y)∩D)
    (yes:common (openSites y∩(W:Set Site)) small) (no:¬common (openSites x∩D) big):
    ∃z∈W,x z≠y z ∧ ∃v:Config,(∀b,v b=x b ∨ v b=y b) ∧ physicalArms z t v:=
  protected_terminals i0 D W _ ht frame (fun i=>(C i).wide (deep i).1 (deep i).2) x y
    (fun i _ ha _ hb=>((C i).val.walk_vertices ha hb).mono (op i))
    (anchors C within apart yes) wd (fun h=>no (looser_targets contains h))

#print axioms anchors
#print axioms circuit_protected
end KiwiLean.R404.Triangular.GPSLocal
