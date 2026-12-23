import KiwiLean.R404.Dec23GPSOwnerCollar
import KiwiLean.R404.Dec23GPSPhysicalCrowdPopulation

/-! A matched macroscopic child cannot be carried by two macroscopic limiting
parent clusters at positive area cost. This deterministic half charges *every*
site of that child in each sufficiently fine mesh, not just its boundary.
All Euclidean-law assumptions (Hausdorff matching) are unmarked and critical. -/
noncomputable section
open Real Set Filter Metric TopologicalSpace MeasureTheory Function
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular.GPSOwner
open GPSNetwork RecordCross
abbrev Piece:=NonemptyCompacts (ℝ×ℝ)

/-- The prelimit sets are actual connected components of the same original
lattice configuration in nested local windows; only connectivity and
distinctness of the two proposed parents are used. Finitely many coarse
meshes may be completely arbitrary. -/
structure MatchedOwners (R:ℕ→ℝ) (W:ℕ→Finset Site) (raw:ℕ→Config) (C:ℕ→Finset Site)
    (a:Piece) (b:Bool→Piece) where
  domain:ℕ→Set Site
  parent:Bool→ℕ→Set Site
  childCloud:ℕ→Piece
  parentCloud:Bool→ℕ→Piece
  childEq:∀ᶠ n in atTop,(childCloud n:Set (ℝ×ℝ))=axialMesh (R n) '' (C n:Set Site)
  parentEq:∀j,∀ᶠ n in atTop,(parentCloud j n:Set (ℝ×ℝ))=axialMesh (R n) '' parent j n
  childLim:Tendsto childCloud atTop (𝓝 a)
  parentLim:∀j,Tendsto (parentCloud j) atTop (𝓝 (b j))
  lattice:∀ᶠ n in atTop,C n⊆W n ∧ domain n⊆openSites (raw n) ∧
    (∀x∈C n,∀y∈C n,Walk (domain n) x y) ∧
    (∀j,∀x∈parent j n,∀y∈parent j n,Walk (domain n) x y) ∧
    (∀x∈parent false n,∀y∈parent true n,¬Walk (domain n) x y)

theorem eventual_population {R:ℕ→ℝ} {W C:ℕ→Finset Site} {raw:ℕ→Config} {a:Piece} {b:Bool→Piece}
    (matchData:MatchedOwners R W raw C a b) (rp:∀ᶠ n in atTop,0<R n)
    (contains:∀j,a≤b j) {s t:ℕ→ℕ} {e ρ:ℝ} (pos:0<e)
    (wide:∃u∈a,∃v∈a,2*ρ<dist u v)
    (scale:∀ᶠ n in atTop,0<s n ∧ s n≤t n ∧ e≤((s n-1:ℕ):ℝ)/R n ∧ (t n:ℝ)/R n≤ρ):
    ∀ᶠ n in atTop,((C n).card:ℝ)≤crowdCount (W n) (s n) (t n) (raw n):=by
  let B:=matchData.parent
  have within (j:Bool):∀ᶠ n in atTop,∀x∈(C n:Set Site),∃y∈B j n,y∈boxAround x (s n-1):=
    physical_collar rp _ _ s (matchData.childEq.and (matchData.parentEq j)) matchData.childLim
      (matchData.parentLim j) (contains j) pos (scale.mono (fun _ z=>z.2.2.1))
  have big:=physical_span rp (fun n=>(C n:Set Site)) t matchData.childEq matchData.childLim wide (scale.mono (fun _ z=>z.2.2.2))
  have pair (j:Bool):∀ᶠ n in atTop,∃x∈B j n,∃y∈B j n,2*t n<latticeDist x y:=by
    obtain ⟨x,hx,y,hy,d⟩:=wide
    exact physical_span rp (B j) t (matchData.parentEq j) (matchData.parentLim j)
      ⟨x,contains j hx,y,contains j hy,d⟩ (scale.mono (fun _ z=>z.2.2.2))
  filter_upwards [matchData.lattice,big,Filter.eventually_all.mpr within,Filter.eventually_all.mpr pair,scale] with n H hc near hb steps
  exact child_count_le H.1 (two_parents_charge (fun j=>B j n) H.2.1 H.2.2.1 H.2.2.2.1 H.2.2.2.2 steps.1 steps.2.1 hc hb near)

#print axioms eventual_population
end KiwiLean.R404.Triangular.GPSOwner
