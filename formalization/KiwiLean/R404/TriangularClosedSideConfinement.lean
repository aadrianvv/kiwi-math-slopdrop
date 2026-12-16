import KiwiLean.R404.TriangularRectangleWalkTrim
import KiwiLean.R404.TriangularPatchGridCover

/-! R404 §8, four closed side crossings confine the open origin
cluster by the exact first-exit argument, without constructing
a surrounding circuit or invoking winding numbers. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def horizontalAxisCrossing (U : Set Site) (a b c d : ℤ) : Prop :=
  ∃ x y, x.1 = a ∧ y.1 = b ∧ Walk (U ∩ latticeAxisRectangle a b c d) x y

def verticalAxisCrossing (U : Set Site) (a b c d : ℤ) : Prop :=
  ∃ x y, x.2 = c ∧ y.2 = d ∧ Walk (U ∩ latticeAxisRectangle a b c d) x y

structure ShieldClosedSides (k l : ℕ) (ω : Config) : Prop where
  top : horizontalAxisCrossing (closedSites ω) (-6*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ))
    (4*(l:ℤ)) (6*(l:ℤ))
  bottom : horizontalAxisCrossing (closedSites ω) (-6*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ))
    (-6*(l:ℤ)) (-4*(l:ℤ))
  left : verticalAxisCrossing (closedSites ω) (-6*(l:ℤ)) (-4*(l:ℤ))
    (-6*(l:ℤ)) (6*(l:ℤ))
  right : verticalAxisCrossing (closedSites ω) ((8*(k:ℤ)+4)*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ))
    (-6*(l:ℤ)) (6*(l:ℤ))

theorem oppositeAxisCrossings_contradiction {a b c d : ℤ} {U V : Set Site}
    (hPlanar : LatticeRectangleCrossingsIntersect) (hab : a < b) (hcd : c < d)
    (hD : Disjoint U V) (hH : horizontalAxisCrossing U a b c d) (hV : verticalAxisCrossing V a b c d) :
    False := by
  obtain ⟨u,v,hu,hv,hh⟩ := hH
  obtain ⟨x,y,hx,hy,hv'⟩ := hV
  obtain ⟨z,hz₁,hz₂⟩ := hPlanar a b c d U V u v x y hab hcd hu hv hx hy hh hv'
  exact Set.disjoint_left.mp hD hz₁.target_mem.1 hz₂.target_mem.1

theorem openSites_disjoint_closedSites (ω : Config) : Disjoint (openSites ω) (closedSites ω) :=
  Set.disjoint_left.mpr fun _ h h' => Bool.false_ne_true (h'.symm.trans h)

theorem reservoirShieldRectangle_eq_axis (k l : ℕ) :
    reservoirShieldRectangle k l =
      latticeAxisRectangle (-6*(l:ℤ)) ((8*(k:ℤ)+6)*(l:ℤ)) (-6*(l:ℤ)) (6*(l:ℤ)) := by
  ext z
  simp only [reservoirShieldRectangle,latticeAxisRectangle,Set.mem_ofPred_eq,neg_mul]

theorem originCluster_subset_rectangle_of_closed_sides
    (hPlanar : LatticeRectangleCrossingsIntersect) {k l : ℕ} (hl : 0 < l) {ω : Config}
    (hSides : ShieldClosedSides k l ω) : originCluster ω ⊆ reservoirShieldRectangle k l := by
  intro x hx
  rw [reservoirShieldRectangle_eq_axis]
  let L := (l:ℤ)
  let A := latticeAxisRectangle (-6*L) ((8*(k:ℤ)+6)*L) (-6*L) (6*L)
  have hl' : 0 < L := by change 0 < (l:ℤ); exact_mod_cast hl
  have hkL : 0 ≤ (k:ℤ)*L := by positivity
  have h0 : (0:Site) ∈ A := ⟨by change -6*L ≤ 0; linarith only [hl'],
    by change 0 ≤ (8*(k:ℤ)+6)*L; linarith only [hl',hkL],
    by change -6*L ≤ 0; linarith only [hl'],by change 0 ≤ 6*L; linarith only [hl']⟩
  have hWalk := mem_originCluster_iff_walk.mp hx
  rcases hWalk.stay_or_first_exit h0 with hStay | ⟨u,v,hU,hUV,_,hOut⟩
  · exact hStay.target_mem.2
  exfalso
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hU.target_mem.2
  have hex : v.1 < -6*L ∨ (8*(k:ℤ)+6)*L < v.1 ∨ v.2 < -6*L ∨ 6*L < v.2 := by
    change ¬ (-6*L ≤ v.1 ∧ v.1 ≤ (8*(k:ℤ)+6)*L ∧ -6*L ≤ v.2 ∧ v.2 ≤ 6*L) at hOut
    omega
  have hH : Walk (openSites ω ∩ {z | -6*L ≤ z.2 ∧ z.2 ≤ 6*L}) 0 u := by
    have H : openSites ω ∩ A ⊆ openSites ω ∩ {z | -6*L ≤ z.2 ∧ z.2 ≤ 6*L} :=
      fun _ hh => ⟨hh.1,hh.2.2.2⟩
    exact hU.mono H
  have hV : Walk (openSites ω ∩ {z | -6*L ≤ z.1 ∧ z.1 ≤ (8*(k:ℤ)+6)*L}) 0 u := by
    have H : openSites ω ∩ A ⊆ openSites ω ∩ {z | -6*L ≤ z.1 ∧ z.1 ≤ (8*(k:ℤ)+6)*L} :=
      fun _ hh => ⟨hh.1,hh.2.1,hh.2.2.1⟩
    exact hU.mono H
  have hD := openSites_disjoint_closedSites ω
  rcases hex with hex | hex | hex | hex
  · have H := adjacent_first_le_add_one (adjacent_symm hUV)
    have hX : u.1 = -6*L := by omega
    have H' : horizontalAxisCrossing (openSites ω) (-6*L) (-4*L) (-6*L) (6*L) :=
      hH.symm.cross_rectangle_horizontal (by omega) hX.le (show -4*L ≤ (0:ℤ) by omega)
    exact oppositeAxisCrossings_contradiction hPlanar (by omega) (by omega) hD H' hSides.left
  · have H := adjacent_first_le_add_one hUV
    have hX : u.1 = (8*(k:ℤ)+6)*L := by omega
    have H' : horizontalAxisCrossing (openSites ω) ((8*(k:ℤ)+4)*L) ((8*(k:ℤ)+6)*L) (-6*L) (6*L) :=
      hH.cross_rectangle_horizontal (by linarith only [hl'])
        (show (0:ℤ) ≤ (8*(k:ℤ)+4)*L by linarith only [hkL,hl']) (by rw [hX])
    exact oppositeAxisCrossings_contradiction hPlanar (by linarith only [hl']) (by omega) hD H' hSides.right
  · have H := adjacent_second_le_add_one (adjacent_symm hUV)
    have hY : u.2 = -6*L := by omega
    have H' : verticalAxisCrossing (openSites ω) (-6*L) ((8*(k:ℤ)+6)*L) (-6*L) (-4*L) :=
      hV.symm.cross_rectangle_vertical (by omega) hY.le (show -4*L ≤ (0:ℤ) by omega)
    exact oppositeAxisCrossings_contradiction hPlanar (by linarith only [hl',hkL]) (by omega)
      hD.symm hSides.bottom H'
  · have H := adjacent_second_le_add_one hUV
    have hY : u.2 = 6*L := by omega
    have H' : verticalAxisCrossing (openSites ω) (-6*L) ((8*(k:ℤ)+6)*L) (4*L) (6*L) :=
      hV.cross_rectangle_vertical (by omega) (show (0:ℤ) ≤ 4*L by omega) (by rw [hY])
    exact oppositeAxisCrossings_contradiction hPlanar (by linarith only [hl',hkL]) (by omega)
      hD.symm hSides.top H'

#print axioms originCluster_subset_rectangle_of_closed_sides

end KiwiLean.R404.Triangular

