import KiwiLean.R404.Dec26OrdinaryFreshBranchProduct
import KiwiLean.R404.Dec26OrdinaryActualListRead
import KiwiLean.R404.Dec26OrdinaryColourCoding

/-! Conditional product law of actual coloured cluster catalogues in
different discovered pockets. Every child keeps an entire same-field
array of cutoffs, colours, and its padded coordinates. No independence
is asserted for different observables in the same pocket. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory FreshForest Function
open scoped Classical BigOperators

theorem same_bits_red {D:Set Site}{w v:Config}(h:Set.EqOn w v D)(b:Bool):
    Set.EqOn (redRepresentative b w) (redRepresentative b v) D := by
  intro x mem
  cases b
  · exact congrArg Bool.not (h mem)
  · exact h mem

def clusterCatalogue {T:Type*} (n:ℕ)(D:Set Site)(fin:D.Finite)(d:T→ℝ)(c:T→Bool)(w:Config)(i:T):ℕ→PointCloud :=
  trueRedSequence n D fin (d i) (redRepresentative (c i) w)

theorem catalogue_local {T:Type*} (n:ℕ)(D:Set Site)(fin:D.Finite)(d:T→ℝ)(c:T→Bool)
    {w v:Config}(h:Set.EqOn w v D):
    clusterCatalogue n D fin d c w=clusterCatalogue n D fin d c v := by
  funext i j
  let a:=redRepresentative (c i) w
  let b:=redRepresentative (c i) v
  have eq:Set.EqOn a b D:=same_bits_red h (c i)
  have region:openSites a∩D=openSites b∩D := by
    ext x; by_cases mem:x∈D
    · simp [openSites,mem,eq mem]
    · simp [mem]
  have bag: rawRedBag n D fin (d i) a=rawRedBag n D fin (d i) b := by
    unfold rawRedBag
    congr 1
  exact congrArg (fun F=>serialRead F j) bag

theorem pocketFinite {V:Set Site}(fin:V.Finite)(F:Set Site)(x:Site):(pocket V F x).Finite :=
  fin.subset fun _ mem=>(pocket_subset _ _ _ mem).1

theorem conditional_cluster_catalogues {I T:Type*} [Fintype I] (p:Icc (0:ℝ) 1)
    (n:ℕ)(V W F:Set Site)(fin:V.Finite)(screen:(Set Site → Set Site) → Prop)
    (positive:0<(siteLaw p).real (outsideCell V W F screen))(x:I→Site)
    (separate:∀ i j,i≠j→¬Walk (unseen V F) (x i) (x j))
    (d:I→T→ℝ)(c:I→T→Bool)(test:I→(T→ℕ→PointCloud)→Prop):
    let E:=fun i=>{w:Config|test i (clusterCatalogue n (pocket V F (x i))
      (pocketFinite fin F (x i)) (d i) (c i) w)}
    (siteLaw p).real (outsideCell V W F screen ∩ ⋂ i,E i) /
      (siteLaw p).real (outsideCell V W F screen) = ∏ i,(siteLaw p).real (E i) := by
  intro E
  apply conditional_branch_product p V W F fin screen positive x separate E
  intro i w v h
  change test i _ ↔ test i _
  exact iff_of_eq (congrArg (test i) (catalogue_local n _ _ (d i) (c i) h))

#print axioms conditional_cluster_catalogues
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end


