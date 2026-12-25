import KiwiLean.R404.RingLostArcContact
import KiwiLean.R404.RingClosedArcSeparation
/-! # Closed-arc hexagons are genuine open-bank hexagons, up to four exact tip contacts -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
def arcTiles {V : Set Site} (D : Pointed V) (a b : ℝ) : Set Site :=
  {x | x∈V ∧ ∃ t∈Icc a b, D.edge t ∈ tile x}
theorem bank_arc_subset {V : Set Site} (D : Pointed V) (a b : ℝ) :
    D.openArcBank a b⊆D.arcTiles a b := by
  rintro x ⟨y,e,tag⟩
  exact ⟨e.inside,D.offset (middle x y),Ioo_subset_Icc_self tag,
    (D.edge_offset e.mem).symm ▸ middle_tile e.adj⟩
theorem arc_any_far {V : Set Site} (D : Pointed V) {a b d e t : ℝ} (mesh : D.Mesh e)
    (apart : ∀ s∈Icc a b, d≤dist (direction s) (direction t))
    {x : Site} (hx : x∈D.arcTiles a b) : d-e≤D.tipDist t x := by
  obtain ⟨vx,s,hs,hit⟩ := hx
  exact D.touched_opposite_far mesh vx hit (apart s hs)
theorem arc_to_bank_charge {I : Type*} {V : Set Site} (D : Pointed V) (theta:I→ℝ)
    (i j:I) {v₀ v₁ e cut out : ℝ} (mesh:D.Mesh e) (ep:0<e) (small:9*e≤cut)
    (l:0≤theta i) (h:theta j≤2*π)
    (sep : ∀t∈Icc v₀ v₁, out+e≤dist (direction t) (direction (theta i)) ∧
      out+e≤dist (direction t) (direction (theta j))) :
    ∀ x∈D.arcTiles (theta i) (theta j), x∉D.openArcBank (theta i) (theta j) →
      ∀ y∈D.arcTiles v₀ v₁, ∃k,D.tipDist (theta k) x≤cut ∧ out≤D.tipDist (theta k) y := by
  intro x hx lost y hy
  obtain ⟨vx,t,ht,hit⟩ := hx
  rcases D.lost_contact mesh ep l h vx ht hit lost with near|near
  · have far := D.arc_any_far mesh (d:=out+e) (fun u hu => (sep u hu).1) hy
    exact ⟨i,near.trans small,by linarith only [far]⟩
  have far := D.arc_any_far mesh (d:=out+e) (fun u hu => (sep u hu).2) hy
  exact ⟨j,near.trans small,by linarith only [far]⟩
#print axioms arc_to_bank_charge
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
