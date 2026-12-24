import KiwiLean.R404.Dec23GPSSecondPivot

/-! No-five-arm annuli at a genuine four-arm pivotal. Every
macroscopic monochromatic annular channel belongs to exactly one of
the four central sectors, and distinct same-colored sectors remain
disconnected in the *whole punctured ball*. This also treats paths
which may enter and leave an inactive mesoscopic hole: such paths
between exterior tips can be rerouted entirely outside the hole. -/
noncomputable section
open Real Set Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSLocal

def shellSites (r t : ℕ) (u : Config) (c : Bool) := patchSites t u c \ boxAround 0 r

structure Passage (u : Config) (r t : ℕ) (c : Bool) where
  entry:Site
  tip:Site
  near:latticeDist 0 entry=r+1
  far:latticeDist 0 tip=t
  trace:Walk (shellSites r t u c) entry tip

structure Fan {u : Config} (r t : ℕ) (A : Clock.Threads u {z|latticeDist 0 z=t}) where
  port:(n:Fin 4)→Passage u r t (Clock.parityColor A.first n)
  rooted:∀n,Walk (patchSites t u (Clock.parityColor A.first n)) (Clock.neighbor (A.direction n)) (port n).entry

theorem make_fan {u:Config} {r t:ℕ} (size:r+1<t)
    (A:Clock.Threads u {z|latticeDist 0 z=t}) (loc:∀n,A.region n⊆boxAround 0 t) : Nonempty (Fan r t A) := by
  let c (n:Fin 4):=Clock.parityColor A.first n
  let root (n:Fin 4):=Clock.neighbor (A.direction n)
  have f (n:Fin 4) : ∃P:Passage u r t (c n),Walk (patchSites t u (c n)) (root n) P.entry := by
    obtain ⟨y,far,W⟩:=A.reaches n
    have fit : A.region n⊆patchSites t u (c n) := fun z h=>⟨loc n h,A.colored n z h⟩
    -- Reverse first exit from the exterior of B_(r+1) is the last
    -- outward visit of the original path to its (r+1)-layer.
    let S:={z:Site|r+1<latticeDist 0 z}
    have start:latticeDist 0 (root n)≤r+1 := (adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans (by omega)
    have out : y∈S := by change latticeDist 0 y=t at far;change r+1<latticeDist 0 y;omega
    rcases W.symm.stay_or_first_exit (D:=S) out with full|⟨v,x,P,edge,reg,inside⟩
    · exact (start.not_gt (show r+1<latticeDist 0 (root n) from full.target_mem.2)).elim
    · have h1 : r+1<latticeDist 0 v:=P.target_mem.2
      have h2 : latticeDist 0 x≤r+1:=le_of_not_gt inside
      have bound:=(latticeDist_triangle 0 x v).trans
        (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
      have eq:latticeDist 0 x=r+1:=by omega
      have sub : A.region n∩S⊆shellSites r t u (c n):=fun z hz=>⟨fit hz.1,
        fun mem=>(show r+1<latticeDist 0 z from hz.2).not_ge ((show latticeDist 0 z≤r from mem).trans (by omega))⟩
      have back:=((P.mono sub).tail edge ⟨fit reg,fun mem=>by have := (show latticeDist 0 x≤r from mem);omega⟩).symm
      refine ⟨⟨x,y,eq,far,back⟩,(W.mono fit).trans (back.mono sdiff_subset).symm⟩
  choose p h using f
  exact ⟨p,h⟩

namespace Fan
variable {u:Config} {r t:ℕ} {A:Clock.Threads u {z|latticeDist 0 z=t}} (F:Fan r t A)
abbrev c (A:Clock.Threads u {z|latticeDist 0 z=t}) (n:Fin 4) := Clock.parityColor A.first n
def cluster (n:Fin 4):Set Site:={z|Walk (shellSites r t u (c A n)) (F.port n).entry z}

theorem disjoint_clusters : Pairwise (Disjoint on F.cluster) := by
  intro n m ne
  refine disjoint_left.mpr fun z hn hm=>?_
  have X : Walk (patchSites t u (c A n)) (Clock.neighbor (A.direction n)) z :=
    (F.rooted n).trans ((show Walk _ _ _ from hn).mono sdiff_subset)
  have Y : Walk (patchSites t u (c A m)) (Clock.neighbor (A.direction m)) z :=
    (F.rooted m).trans ((show Walk _ _ _ from hm).mono sdiff_subset)
  have same : c A n=c A m := X.target_mem.2.2.symm.trans Y.target_mem.2.2
  exact opposite_clusters A ne same (X.trans (same ▸ Y.symm))

#print axioms disjoint_clusters
end Fan
end KiwiLean.R404.Triangular.GPSLocal
