import KiwiLean.R398.RSWStripGeometry

/-! A horizontal path and a vertical path meet when their rectangles
overlap in a corner. Both paths are first trimmed to the common
rectangle, without losing their original connectivity witnesses. -/

namespace KiwiLean.R404.Triangular

open Set
open scoped Classical
noncomputable section

theorem Walk.crosses_row_slab {S : Set Site} {x y : Site} (p : Walk S x y)
    {a b : ℤ} (hab : a < b) (hx : x.2 ≤ a) (hy : b ≤ y.2) :
    ∃ u v : Site, u.2 = a ∧ v.2 = b ∧ Walk (S ∩ {z | a ≤ z.2 ∧ z.2 ≤ b}) u v := by
  let swap := orientSite true false
  have v : Walk (swap '' S) (swap x) (swap y) :=
    p.orient_of_mapsTo true false (fun _ hz => mem_image_of_mem swap hz)
  obtain ⟨l,r,hl,hr,q⟩ := v.crosses_coordinate_slab hab hx hy
  refine ⟨swap l,swap r,hl,hr,q.orient_of_mapsTo true false ?_⟩
  intro z hz
  obtain ⟨u,hu,hu'⟩ := hz.1
  have he : swap z = u := (congrArg swap hu').symm.trans (orientSite_involutive true false u)
  refine ⟨?_,hz.2⟩
  change swap z ∈ S
  rwa [he]

theorem rectangular_walks_meet_in_corner
    {x y x' y' : ℤ} {w h w' h' : ℕ} (hw' : 0 < w') (hh : 0 < h)
    (hx : x ≤ x') (hx' : x'+(w':ℤ) ≤ x+(w:ℤ))
    (hy : y' ≤ y) (hy' : y+(h:ℤ) ≤ y'+(h':ℤ))
    {A B : Set Site}
    (hA : A ⊆ axisRectangle x y w h) (hB : B ⊆ axisRectangle x' y' w' h')
    {l r b t : Site} (hl : l.1=x) (hr : r.1=x+(w:ℤ))
    (hb : b.2=y') (ht : t.2=y'+(h':ℤ)) (p : Walk A l r) (q : Walk B b t) :
    ∃ z, Walk A l z ∧ Walk B b z := by
  have pp : Walk (A ∩ {z | Walk A l z}) l r :=
    p.restrict_of_component (fun _ hz => hz)
  have qq : Walk (B ∩ {z | Walk B b z}) b t :=
    q.restrict_of_component (fun _ hz => hz)
  obtain ⟨L,R,hL,hR,po⟩ := pp.crosses_coordinate_slab (by omega : x' < x'+(w':ℤ))
    (by omega : l.1 ≤ x') (by omega : x'+(w':ℤ) ≤ r.1)
  obtain ⟨D,U,hD,hU,qo⟩ := qq.crosses_row_slab (by omega : y < y+(h:ℤ))
    (by omega : b.2 ≤ y) (by omega : y+(h:ℤ) ≤ t.2)
  have rA : (A ∩ {z | Walk A l z}) ∩ {z | x' ≤ z.1 ∧ z.1 ≤ x'+(w':ℤ)} ⊆
      axisRectangle x' y w' h :=
    fun z hz => ⟨hz.2,(hA hz.1.1).2⟩
  have rB : (B ∩ {z | Walk B b z}) ∩ {z | y ≤ z.2 ∧ z.2 ≤ y+(h:ℤ)} ⊆
      axisRectangle x' y w' h :=
    fun z hz => ⟨(hB hz.1.1).1,hz.2⟩
  obtain ⟨z,hz,hz'⟩ := perpendicular_walks_meet hw' rA rB hL hR hD hU po qo
  exact ⟨z,hz.target_mem.1.2,hz'.target_mem.1.2⟩

#print axioms rectangular_walks_meet_in_corner

end
end KiwiLean.R404.Triangular

