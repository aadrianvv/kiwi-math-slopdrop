import KiwiLean.R404.FillRim
import KiwiLean.R404.Dec23GPSLocalSurgery

/-! # Replacing a single disk inside any monochromatic connection -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}

structure Change (i : Site) (r s : ℕ) (u v : Config) : Prop where
  wide : r+1 < s
  same : EqOn u v (boxAround i r)ᶜ
  hub : u i = v i
  left : physicalArms i s u
  right : physicalArms i s v
  free : safe (shiftConfig i u) r s
  clear : safe (shiftConfig i v) r s

structure Move (i : Site) (r s : ℕ) (u v : Config) : Prop where
  wide : r+1 < s
  same : EqOn u v (boxAround i r)ᶜ
  rim : ∀ {a : Bool} {x y : Site}, latticeDist 0 x = s → latticeDist 0 y = s →
    (Walk (palette s (shiftConfig i u) a) x y ↔ Walk (palette s (shiftConfig i v) a) x y)

theorem Move.symm (H : Move i r s u v) : Move i r s v u :=
  ⟨H.wide,H.same.symm,fun {_ _ _} l m => (H.rim l m).symm⟩

theorem Change.move (H : Change i r s u v) : Move i r s u v := by
  have wide := H.wide
  refine ⟨wide,H.same,?_⟩
  intro a l m hl hm
  have same : EqOn (shiftConfig i u) (shiftConfig i v) (boxAround 0 r)ᶜ := by
    intro z hz
    exact H.same (x:=i+z) (show ¬latticeDist i (i+z) ≤ r by rw [origin_dist_moved];exact hz)
  have hub : shiftConfig i u 0 = shiftConfig i v 0 := by simpa [shiftConfig] using H.hub
  have left := (physical_shift i 0 s u).mp (by simpa only [add_zero] using H.left)
  have right := (physical_shift i 0 s v).mp (by simpa only [add_zero] using H.right)
  exact ⟨rim_move wide same hub left right H.free H.clear hl hm,
    rim_move wide same.symm hub.symm right left H.clear H.free hl hm⟩

theorem Move.walk (H : Move i r s u v) {U V : Set Site}
    (outside : ∀ z, z ∉ boxAround i r → (z∈U ↔ z∈V))
    (first : ∀ z∈boxAround i s, z∈U ↔ u z = a)
    (last : ∀ z∈boxAround i s, z∈V ↔ v z = a)
    (hx : s ≤ latticeDist i x) (hy : s ≤ latticeDist i y) :
    Walk U x y ↔ Walk V x y := by
  have wide := H.wide
  apply exterior_replacement (z:=i) (t:=s) (fun z hz => outside z
    (show ¬latticeDist i z ≤ r by omega)) ?_ hx hy
  intro l m hl hm
  rw [shifted_walk (U∩boxAround i s) i,shifted_walk (V∩boxAround i s) i]
  have translate {D : Set Site} {w : Config}
      (h : ∀ z∈boxAround i s, z∈D ↔ w z = a) :
      (fun z : Site => i+z) ⁻¹' (D∩boxAround i s) = palette s (shiftConfig i w) a := by
    ext z
    have e : i+z ∈ boxAround i s ↔ z ∈ boxAround 0 s :=
      by change latticeDist i (i+z) ≤ s ↔ latticeDist 0 z ≤ s; rw [origin_dist_moved]
    exact ⟨fun hz => ⟨e.mp hz.2,(h _ hz.2).mp hz.1⟩,
      fun hz => ⟨(h _ (e.mpr hz.1)).mpr hz.2,e.mpr hz.1⟩⟩
  rw [translate first, translate last]
  have tr (z : Site) : latticeDist 0 (-i+z) = latticeDist i z := by
    rw [←origin_dist_moved i,add_neg_cancel_left]
  exact H.rim ((tr l).trans hl) ((tr m).trans hm)

theorem Change.walk (H : Change i r s u v) {U V : Set Site}
    (outside : ∀ z, z ∉ boxAround i r → (z∈U ↔ z∈V))
    (first : ∀ z∈boxAround i s, z∈U ↔ u z = a)
    (last : ∀ z∈boxAround i s, z∈V ↔ v z = a)
    (hx : s ≤ latticeDist i x) (hy : s ≤ latticeDist i y) :
    Walk U x y ↔ Walk V x y :=
  H.move.walk outside first last hx hy

#print axioms Change.walk
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
