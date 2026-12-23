import KiwiLean.R412.SearchStaticRulerCap
import KiwiLean.R412.SearchStaticTagWork
/-! An actual finite rail store, including the accepted support colours,
the halo and its all-pairs table, computed from scanned graph and tag records.
All finite-set scans and source adjacency accesses are paid for. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Stretch.Cone.Run ForestMeter
variable {X:Type} [DecidableEq X] [Fintype X]
structure Rail (X:Type) where
  mask:Finset X
  halo:Finset X
  desk:ForestRead.Store X
def buildRail (e:EdgeQ X) (c:ℕ) (xs:List X) (p:X→Bool×ℕ) (radius:ℕ) : Rail X×ℕ :=
  let a:=maskList p xs;let g:=edgeVal e;let d:=BFSWork.allPairs g xs
  let T:=StoredHalo.shell d.1 a.1 radius xs;let z:=StoredHalo.make g xs a.1 radius
  (⟨a.1,T,z.1⟩,a.2+2*(z.2+d.2+xs.length^2+8)*(c+1)+5)
theorem buildRail_spec (e:EdgeQ X) (c:ℕ) (xs:List X) (hx:∀x,x∈xs) (p:X→Bool×ℕ) (radius:ℕ) :
    let a:=(buildRail e c xs p radius).1
    a.mask=Finset.univ.filter (fun x=>(p x).1=true) ∧ a.halo=neighborhood (edgeVal e) a.mask radius ∧
    ∀ x y,(ForestRead.fetch (x,y) a.desk).1=rank (haloGraph (edgeVal e) a.mask radius) x y := by
  let U:=(maskList p xs).1;let g:=edgeVal e
  have E:xs.toFinset=Finset.univ:=Finset.eq_univ_of_forall (fun x=>List.mem_toFinset.mpr (hx x))
  refine ⟨?_,StoredHalo.shell_eq g xs hx U radius,StoredHalo.make_read g xs hx U radius⟩
  change (maskList p xs).1=_;rw [maskList_value,E]
def buildRailCost (n c t:ℕ) :=
  n*(t+n+3)+2*(StoredHalo.bill n+4*(n+2)^6+n^2+8)*(c+1)+5
theorem buildRail_work (e:EdgeQ X) (c:ℕ) (xs:List X) (hl:xs.length=Fintype.card X)
    (p:X→Bool×ℕ) (t:ℕ) (H:∀x,(p x).2≤t) (r:ℕ) :
    (buildRail e c xs p r).2≤buildRailCost (Fintype.card X) c t := by
  let U:=(maskList p xs).1;let g:=edgeVal e;let n:=Fintype.card X
  have A:=maskList_work p t H xs;rw [hl] at A
  have B:=StoredHalo.charge g xs hl U r;have C:=ForestRead.all_probes g xs hl
  change (maskList p xs).2+2*((StoredHalo.make g xs U r).2+(BFSWork.allPairs g xs).2+xs.length^2+8)*(c+1)+5≤_
  unfold buildRailCost;rw [hl];gcongr
theorem buildRail_size (e:EdgeQ X) (c:ℕ) (xs:List X) (p:X→Bool×ℕ) (r:ℕ) :
    (buildRail e c xs p r).1.desk.length=xs.length^2 := by
  have h (g:Adj X) (l:List (X×X)) : (BFSWork.table g xs l).1.length=l.length := by
    induction l with
    | nil=>rfl
    | cons x l ih=>simp only [BFSWork.table,List.length_cons,ih]
  change (BFSWork.table _ xs (xs ×ˢ xs)).1.length=_;rw [h,List.length_product,pow_two]
def haloEdge (e:EdgeQ X) (a:Rail X) := inducedQ e a.halo
def deskDist (a:Rail X) (x y:X) := ForestRead.fetch (y,x) a.desk
def signedTwice (a:Rail X) (o x y:X) :=
  let i:=if x∈a.mask then x else o;let j:=if y∈a.mask then y else o
  let h:=deskDist a i j
  (h.1,h.2+2*a.mask.card+6)
theorem signedTwice_spec (e:EdgeQ X) (c:ℕ) (xs:List X) (H:∀u,u∈xs) (p:X→Bool×ℕ) (r:ℕ) (o x y:X) :
    let a:=(buildRail e c xs p r).1;(signedTwice a o x y).1=haloTable (edgeVal e) a.mask r o x y :=
  StoredHalo.make_read (edgeVal e) xs H (maskList p xs).1 r _ _
theorem signedTwice_work (a:Rail X) (o x y:X) : (signedTwice a o x y).2≤a.desk.length+2*Fintype.card X+6 := by
  let i:=if x∈a.mask then x else o;let j:=if y∈a.mask then y else o
  have H:=ForestRead.fetch_cost (j,i) a.desk;have C:=a.mask.card_le_univ
  change (ForestRead.fetch (j,i) a.desk).2+2*a.mask.card+6≤_;omega
#print axioms buildRail_spec
#print axioms buildRail_work
#print axioms signedTwice_spec
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
