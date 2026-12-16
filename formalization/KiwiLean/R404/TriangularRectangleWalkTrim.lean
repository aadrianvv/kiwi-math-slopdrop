import KiwiLean.R404.TriangularReservoirResampling

/-! Locally finite triangular walks can be cut to an exact crossing
of any coordinate strip. Also state the elementary planar fact
needed to join horizontal and vertical walks in one rectangle. -/

noncomputable section

open Set Relation Function
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

def latticeAxisRectangle (a b c d : ℤ) : Set Site :=
  {z | a ≤ z.1 ∧ z.1 ≤ b ∧ c ≤ z.2 ∧ z.2 ≤ d}

def closedSites (ω : Config) : Set Site := {z | ω z = false}

/-- The ordinary deterministic planar crossing statement, for two
walks with endpoints on opposite pairs of sides of the same lattice
rectangle. The output is a common visited vertex, not a probability
bound. -/
def LatticeRectangleCrossingsIntersect : Prop :=
  ∀ (a b c d : ℤ) (U V : Set Site) (u v x y : Site),
    a < b → c < d → u.1 = a → v.1 = b → x.2 = c → y.2 = d →
    Walk (U ∩ latticeAxisRectangle a b c d) u v →
    Walk (V ∩ latticeAxisRectangle a b c d) x y →
      ∃ z, Walk (U ∩ latticeAxisRectangle a b c d) u z ∧
        Walk (V ∩ latticeAxisRectangle a b c d) x z

theorem adjacent_first_le_add_one {x y : Site} (h : adjacent x y) : y.1 ≤ x.1+1 := by
  have H := adjacent_latticeDist_le_one h
  have Hb : (y.1-x.1).natAbs ≤ 1 := (le_max_left ..).trans H
  have Hc : |y.1-x.1| ≤ (1:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Hb
  linarith only [(abs_le.mp Hc).2]

theorem adjacent_second_le_add_one {x y : Site} (h : adjacent x y) : y.2 ≤ x.2+1 := by
  have H := adjacent_latticeDist_le_one h
  have Hb : (y.2-x.2).natAbs ≤ 1 := (le_max_right ..).trans H
  have Hc : |y.2-x.2| ≤ (1:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Hb
  linarith only [(abs_le.mp Hc).2]

namespace Walk

private theorem suffix_above_coord {U : Set Site} {x y : Site} (h : Walk U x y)
    (f : Site → ℤ) (hStep : ∀ ⦃u v⦄, adjacent u v → f v ≤ f u+1)
    {a : ℤ} (hx : f x ≤ a) (hy : a ≤ f y) :
    ∃ u, f u = a ∧ Walk (U ∩ {z | a ≤ f z}) u y := by
  obtain ⟨hxU,hw⟩ := h
  induction hw with
  | refl => exact ⟨x,le_antisymm hx hy,Walk.refl ⟨hxU,hy⟩⟩
  | @tail z v _ he ih =>
    by_cases hz : a ≤ f z
    · obtain ⟨u,hu,huv⟩ := ih hz
      exact ⟨u,hu,huv.tail he.1 ⟨he.2,hy⟩⟩
    · exact ⟨v,by have H := hStep he.1; omega,Walk.refl ⟨he.2,hy⟩⟩

private theorem prefix_hit_coord {U : Set Site} {x y : Site} (h : Walk U x y)
    (f : Site → ℤ) (hStep : ∀ ⦃u v⦄, adjacent u v → f v ≤ f u+1)
    {b : ℤ} (hx : f x ≤ b) (hy : b ≤ f y) :
    ∃ v, f v = b ∧ Walk (U ∩ {z | f z ≤ b}) x v := by
  suffices H : (f y < b ∧ Walk (U ∩ {z | f z ≤ b}) x y) ∨
      ∃ v, f v = b ∧ Walk (U ∩ {z | f z ≤ b}) x v from
    H.elim (fun h => (not_lt_of_ge hy h.1).elim) id
  clear hy
  obtain ⟨hxU,hw⟩ := h
  induction hw with
  | refl =>
    by_cases he : f x = b
    · exact .inr ⟨x,he,Walk.refl ⟨hxU,hx⟩⟩
    · exact .inl ⟨lt_of_le_of_ne hx he,Walk.refl ⟨hxU,hx⟩⟩
  | @tail z v _ he ih =>
    rcases ih with ⟨hz,hw⟩ | hearly
    · by_cases hv : f v < b
      · exact .inl ⟨hv,hw.tail he.1 ⟨he.2,hv.le⟩⟩
      · have hv' : f v = b := by have H := hStep he.1; omega
        exact .inr ⟨v,hv',hw.tail he.1 ⟨he.2,hv'.le⟩⟩
    · exact .inr hearly

theorem cross_coord_strip {U : Set Site} {x y : Site} (h : Walk U x y) (f : Site → ℤ)
    (hStep : ∀ ⦃u v⦄, adjacent u v → f v ≤ f u+1)
    {a b : ℤ} (hab : a ≤ b) (hx : f x ≤ a) (hy : b ≤ f y) :
    ∃ u v, f u = a ∧ f v = b ∧ Walk (U ∩ {z | a ≤ f z ∧ f z ≤ b}) u v := by
  obtain ⟨u,hu,hTail⟩ := h.suffix_above_coord f hStep hx (hab.trans hy)
  obtain ⟨v,hv,hStart⟩ := hTail.prefix_hit_coord f hStep (hu.trans_le hab) hy
  have H : (U ∩ {z | a ≤ f z}) ∩ {z | f z ≤ b} ⊆ U ∩ {z | a ≤ f z ∧ f z ≤ b} := by
    intro z hz
    exact ⟨hz.1.1,hz.1.2,hz.2⟩
  exact ⟨u,v,hu,hv,hStart.mono H⟩

theorem cross_rectangle_horizontal {U : Set Site} {x y : Site} {a b c d : ℤ}
    (h : Walk (U ∩ {z | c ≤ z.2 ∧ z.2 ≤ d}) x y) (hab : a ≤ b) (hx : x.1 ≤ a) (hy : b ≤ y.1) :
    ∃ u v, u.1 = a ∧ v.1 = b ∧ Walk (U ∩ latticeAxisRectangle a b c d) u v := by
  obtain ⟨u,v,hu,hv,hW⟩ := h.cross_coord_strip Prod.fst (fun {_ _} h => adjacent_first_le_add_one h) hab hx hy
  have H : (U ∩ {z | c ≤ z.2 ∧ z.2 ≤ d}) ∩ {z | a ≤ z.1 ∧ z.1 ≤ b} ⊆ U ∩ latticeAxisRectangle a b c d := by
    intro z hz
    exact ⟨hz.1.1,hz.2.1,hz.2.2,hz.1.2.1,hz.1.2.2⟩
  exact ⟨u,v,hu,hv,hW.mono H⟩

theorem cross_rectangle_vertical {U : Set Site} {x y : Site} {a b c d : ℤ}
    (h : Walk (U ∩ {z | a ≤ z.1 ∧ z.1 ≤ b}) x y) (hcd : c ≤ d) (hx : x.2 ≤ c) (hy : d ≤ y.2) :
    ∃ u v, u.2 = c ∧ v.2 = d ∧ Walk (U ∩ latticeAxisRectangle a b c d) u v := by
  obtain ⟨u,v,hu,hv,hW⟩ := h.cross_coord_strip Prod.snd (fun {_ _} h => adjacent_second_le_add_one h) hcd hx hy
  have H : (U ∩ {z | a ≤ z.1 ∧ z.1 ≤ b}) ∩ {z | c ≤ z.2 ∧ z.2 ≤ d} ⊆ U ∩ latticeAxisRectangle a b c d := by
    intro z hz
    exact ⟨hz.1.1,hz.1.2.1,hz.1.2.2,hz.2.1,hz.2.2⟩
  exact ⟨u,v,hu,hv,hW.mono H⟩

end Walk

#print axioms Walk.cross_rectangle_horizontal
#print axioms Walk.cross_rectangle_vertical

end KiwiLean.R404.Triangular

