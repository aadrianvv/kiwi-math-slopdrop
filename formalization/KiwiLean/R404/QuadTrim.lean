import KiwiLean.R404.QuadSlit

/-! Trim both wired boundary columns from a horizontal
walk. The two retained endpoints have actual incident edges
to the corresponding wires. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open Relation

def middleBand (s : ℕ) (W : Set Site) := W ∩ {u | (s:ℤ) < u.1 ∧ u.1 < 2*(s:ℤ)}

def spans (s : ℕ) (W : Set Site) :=
  ∃ a ∈ W, ∃ b ∈ W, a.1 = (s:ℤ) ∧ b.1 = 2*(s:ℤ) ∧
    ∃ x y, adjacent a x ∧ adjacent y b ∧ Walk (middleBand s W) x y

theorem trim {s : ℕ} (big : 1 < s) {W : Set Site} {x y : Site}
    (path : Walk W x y) (left : x.1 = (s:ℤ)) (right : y.1 = 2*(s:ℤ)) :
    spans s W := by
  obtain ⟨start,p⟩ := path
  have check (z) (w : ReflTransGen (fun u v => adjacent u v ∧ v ∈ W) x z) :
      (z ∈ W ∧ z.1 ≤ (s:ℤ)) ∨
      (z.1 < 2*(s:ℤ) ∧ ∃ a ∈ W, a.1 = (s:ℤ) ∧ ∃ b, adjacent a b ∧ Walk (middleBand s W) b z) ∨
      spans s W := by
    induction w with
    | refl => exact .inl ⟨start,left.le⟩
    | @tail a b _ e ih =>
      have step := adjacent_first_le e.1
      by_cases low : b.1 ≤ (s:ℤ)
      · exact .inl ⟨e.2,low⟩
      rcases ih with ⟨mem,lo⟩|⟨up,c,hc,west,d,first,part⟩|done
      · exact .inr (.inl ⟨by omega,a,mem,by omega,b,e.1,.refl ⟨e.2,by omega,by omega⟩⟩)
      · by_cases less : b.1 < 2*(s:ℤ)
        · exact .inr (.inl ⟨less,c,hc,west,d,first,part.tail e.1 ⟨e.2,by omega,less⟩⟩)
        exact .inr (.inr ⟨c,hc,b,e.2,west,by omega,d,a,first,e.1,part⟩)
      exact .inr (.inr done)
  rcases check y p with ⟨_,h⟩|⟨h,_⟩|h
  · omega
  · omega
  exact h

theorem horizontal_iff {s : ℕ} (big : 1 < s) {W : Set Site}
    (fit : W ⊆ attachmentRectangle s) (ω : Config) :
    ω ∈ horizontal s W ↔ spans s (W ∩ openSites ω) := by
  constructor
  · rintro ⟨r,h,all⟩
    have path := r.vertices_connected (x:=r.path 0) ⟨0,rfl⟩
      (show r.path (Fin.last (r.length+1)) ∈ r.vertices from ⟨_,rfl⟩)
    exact trim big (path.mono (subset_inter h all)) r.left r.right
  rintro ⟨a,ma,b,mb,l,r,x,y,ax,yb,p⟩
  have walk := ((p.mono inter_subset_left).symm.tail (adjacent_symm ax) ma).symm.tail yb mb
  obtain ⟨q,h⟩ := RectangleCrossing.exists_vertices_subset_of_walk
    (inter_subset_left.trans fit) (by omega) l r walk
  exact ⟨q,fun _ m => (h m).1,fun _ m => (h m).2⟩

#print axioms horizontal_iff

end
end KiwiLean.R404.Triangular.QuadLimit
