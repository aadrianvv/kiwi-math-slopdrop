import KiwiLean.R398.CrosscutRibbonGeometry

/-! A strict crossing carries a left and right sequence of actual
triangular cells. At an interior crossing vertex, moving around
the star on either side avoids the only two primal darts of that
crossing. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace PlaneCell

def direction {a b : Site} (e : adjacent a b) : Fin 6 :=
  (starRay_surjective_neighbor e).choose

theorem direction_ray {a b : Site} (e : adjacent a b) : starRay a (direction e) = b :=
  (starRay_surjective_neighbor e).choose_spec

theorem starRay_direction {a b : Site} (e : adjacent a b) {i : Fin 6} (h : starRay a i = b) :
    direction e = i := starRay_injective a ((direction_ray e).trans h.symm)

def leftCell {a b : Site} (e : adjacent a b) : PlaneCell := star a (direction e+1)
def rightCell {a b : Site} (e : adjacent a b) : PlaneCell := star a (direction e)

private theorem reverse_ray (q : Site) (i : Fin 6) : starRay (starRay q i) (i+3) = q := by
  obtain ⟨a,b⟩ := q
  fin_cases i <;> simp [starRay]

private theorem reverse_stars (q : Site) (i : Fin 6) :
    star (starRay q i) (i+3) = star q (i+1) ∧ star (starRay q i) (i+3+1) = star q i := by
  fin_cases i <;> simp [star,starRay]

theorem leftCell_reverse {a b : Site} (e : adjacent a b) :
    leftCell (adjacent_symm e) = rightCell e := by
  have hh : starRay b (direction e+3) = a := by
    exact (congrArg (fun x => starRay x (direction e+3)) (direction_ray e)).symm.trans
      (reverse_ray a (direction e))
  unfold leftCell rightCell
  rw [starRay_direction (adjacent_symm e) hh]
  exact (congrArg (fun x => star x (direction e+3+1)) (direction_ray e)).symm.trans
    (reverse_stars a (direction e)).2

theorem rightCell_reverse {a b : Site} (e : adjacent a b) :
    rightCell (adjacent_symm e) = leftCell e := (leftCell_reverse (adjacent_symm e)).symm

theorem oriented_edge_cells {a b : Site} (e : adjacent a b) :
    EdgeBetween (leftCell e) (rightCell e) a b ∨
    EdgeBetween (rightCell e) (leftCell e) a b ∨
    EdgeBetween (leftCell e) (rightCell e) b a ∨
    EdgeBetween (rightCell e) (leftCell e) b a := by
  have h := star_side_cases a (direction e)
  simp only [direction_ray] at h
  unfold leftCell rightCell
  tauto

theorem star_inBand_of_strict {s : ℕ} {q : Site}
    (h₁ : (s:ℤ) < q.1) (h₂ : q.1 < 2*(s:ℤ)) (i : Fin 6) : inBand s (star q i) := by
  fin_cases i <;> simp [inBand,star,origin] <;> omega

/-- Deleting the two specified rays from a six-cell cyclic star, the
preceding cell of one deletion connects to the following cell of
the other on each of the two arcs. -/
theorem join_star_around_two {S : Set Plane} (f : Fin 6 → Plane)
    (m : ∀ i, f i ∈ S) {a b : Fin 6} (ne : a ≠ b)
    (along : ∀ j : Fin 6, j ≠ a → j ≠ b → JoinedIn S (f j) (f (j+1))) :
    JoinedIn S (f a) (f (b+1)) ∧ JoinedIn S (f (a+1)) (f b) := by
  fin_cases a <;> fin_cases b
  · exact (ne rfl).elim
  · exact ⟨((((along 5 (by decide) (by decide)).symm).trans ((along 4 (by decide) (by decide)).symm)).trans ((along 3 (by decide) (by decide)).symm)).trans ((along 2 (by decide) (by decide)).symm),JoinedIn.refl (m 1)⟩
  · exact ⟨(((along 5 (by decide) (by decide)).symm).trans ((along 4 (by decide) (by decide)).symm)).trans ((along 3 (by decide) (by decide)).symm),(along 1 (by decide) (by decide))⟩
  · exact ⟨((along 5 (by decide) (by decide)).symm).trans ((along 4 (by decide) (by decide)).symm),((along 1 (by decide) (by decide))).trans ((along 2 (by decide) (by decide)))⟩
  · exact ⟨(along 5 (by decide) (by decide)).symm,(((along 1 (by decide) (by decide))).trans ((along 2 (by decide) (by decide)))).trans ((along 3 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 0),((((along 1 (by decide) (by decide))).trans ((along 2 (by decide) (by decide)))).trans ((along 3 (by decide) (by decide)))).trans ((along 4 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 1),((((along 2 (by decide) (by decide))).trans ((along 3 (by decide) (by decide)))).trans ((along 4 (by decide) (by decide)))).trans ((along 5 (by decide) (by decide)))⟩
  · exact (ne rfl).elim
  · exact ⟨((((along 0 (by decide) (by decide)).symm).trans ((along 5 (by decide) (by decide)).symm)).trans ((along 4 (by decide) (by decide)).symm)).trans ((along 3 (by decide) (by decide)).symm),JoinedIn.refl (m 2)⟩
  · exact ⟨(((along 0 (by decide) (by decide)).symm).trans ((along 5 (by decide) (by decide)).symm)).trans ((along 4 (by decide) (by decide)).symm),(along 2 (by decide) (by decide))⟩
  · exact ⟨((along 0 (by decide) (by decide)).symm).trans ((along 5 (by decide) (by decide)).symm),((along 2 (by decide) (by decide))).trans ((along 3 (by decide) (by decide)))⟩
  · exact ⟨(along 0 (by decide) (by decide)).symm,(((along 2 (by decide) (by decide))).trans ((along 3 (by decide) (by decide)))).trans ((along 4 (by decide) (by decide)))⟩
  · exact ⟨(along 1 (by decide) (by decide)).symm,(((along 3 (by decide) (by decide))).trans ((along 4 (by decide) (by decide)))).trans ((along 5 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 2),((((along 3 (by decide) (by decide))).trans ((along 4 (by decide) (by decide)))).trans ((along 5 (by decide) (by decide)))).trans ((along 0 (by decide) (by decide)))⟩
  · exact (ne rfl).elim
  · exact ⟨((((along 1 (by decide) (by decide)).symm).trans ((along 0 (by decide) (by decide)).symm)).trans ((along 5 (by decide) (by decide)).symm)).trans ((along 4 (by decide) (by decide)).symm),JoinedIn.refl (m 3)⟩
  · exact ⟨(((along 1 (by decide) (by decide)).symm).trans ((along 0 (by decide) (by decide)).symm)).trans ((along 5 (by decide) (by decide)).symm),(along 3 (by decide) (by decide))⟩
  · exact ⟨((along 1 (by decide) (by decide)).symm).trans ((along 0 (by decide) (by decide)).symm),((along 3 (by decide) (by decide))).trans ((along 4 (by decide) (by decide)))⟩
  · exact ⟨((along 2 (by decide) (by decide)).symm).trans ((along 1 (by decide) (by decide)).symm),((along 4 (by decide) (by decide))).trans ((along 5 (by decide) (by decide)))⟩
  · exact ⟨(along 2 (by decide) (by decide)).symm,(((along 4 (by decide) (by decide))).trans ((along 5 (by decide) (by decide)))).trans ((along 0 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 3),((((along 4 (by decide) (by decide))).trans ((along 5 (by decide) (by decide)))).trans ((along 0 (by decide) (by decide)))).trans ((along 1 (by decide) (by decide)))⟩
  · exact (ne rfl).elim
  · exact ⟨((((along 2 (by decide) (by decide)).symm).trans ((along 1 (by decide) (by decide)).symm)).trans ((along 0 (by decide) (by decide)).symm)).trans ((along 5 (by decide) (by decide)).symm),JoinedIn.refl (m 4)⟩
  · exact ⟨(((along 2 (by decide) (by decide)).symm).trans ((along 1 (by decide) (by decide)).symm)).trans ((along 0 (by decide) (by decide)).symm),(along 4 (by decide) (by decide))⟩
  · exact ⟨(((along 3 (by decide) (by decide)).symm).trans ((along 2 (by decide) (by decide)).symm)).trans ((along 1 (by decide) (by decide)).symm),(along 5 (by decide) (by decide))⟩
  · exact ⟨((along 3 (by decide) (by decide)).symm).trans ((along 2 (by decide) (by decide)).symm),((along 5 (by decide) (by decide))).trans ((along 0 (by decide) (by decide)))⟩
  · exact ⟨(along 3 (by decide) (by decide)).symm,(((along 5 (by decide) (by decide))).trans ((along 0 (by decide) (by decide)))).trans ((along 1 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 4),((((along 5 (by decide) (by decide))).trans ((along 0 (by decide) (by decide)))).trans ((along 1 (by decide) (by decide)))).trans ((along 2 (by decide) (by decide)))⟩
  · exact (ne rfl).elim
  · exact ⟨((((along 3 (by decide) (by decide)).symm).trans ((along 2 (by decide) (by decide)).symm)).trans ((along 1 (by decide) (by decide)).symm)).trans ((along 0 (by decide) (by decide)).symm),JoinedIn.refl (m 5)⟩
  · exact ⟨((((along 4 (by decide) (by decide)).symm).trans ((along 3 (by decide) (by decide)).symm)).trans ((along 2 (by decide) (by decide)).symm)).trans ((along 1 (by decide) (by decide)).symm),JoinedIn.refl (m 0)⟩
  · exact ⟨(((along 4 (by decide) (by decide)).symm).trans ((along 3 (by decide) (by decide)).symm)).trans ((along 2 (by decide) (by decide)).symm),(along 0 (by decide) (by decide))⟩
  · exact ⟨((along 4 (by decide) (by decide)).symm).trans ((along 3 (by decide) (by decide)).symm),((along 0 (by decide) (by decide))).trans ((along 1 (by decide) (by decide)))⟩
  · exact ⟨(along 4 (by decide) (by decide)).symm,(((along 0 (by decide) (by decide))).trans ((along 1 (by decide) (by decide)))).trans ((along 2 (by decide) (by decide)))⟩
  · exact ⟨JoinedIn.refl (m 5),((((along 0 (by decide) (by decide))).trans ((along 1 (by decide) (by decide)))).trans ((along 2 (by decide) (by decide)))).trans ((along 3 (by decide) (by decide)))⟩
  · exact (ne rfl).elim

end PlaneCell

namespace RectangleCrossing

open PlaneCell

variable {s : ℕ} (r : RectangleCrossing s)

private theorem index_x {i : Fin (r.length+2)} :
    (s:ℤ) ≤ (r.path i).1 ∧ (r.path i).1 ≤ 2*(s:ℤ) := (r.inside i).1

private theorem strict_index_x {i : Fin (r.length+2)}
    (hi : i ≠ 0) (hj : i ≠ Fin.last (r.length+1)) :
    (s:ℤ) < (r.path i).1 ∧ (r.path i).1 < 2*(s:ℤ) := by
  have h := r.index_x (i := i)
  by_contra! h'
  have hEq : (r.path i).1 = (s:ℤ) ∨ (r.path i).1 = 2*(s:ℤ) := by omega
  exact (r.sideOnly i hEq).elim hi hj

theorem crossing_edge_cells_inBand (hs : 0 < s) (i : Fin (r.length+1)) :
    inBand s (leftCell (r.edge i)) ∧ inBand s (rightCell (r.edge i)) := by
  have hV : (r.path i.castSucc).1 = (r.path i.succ).1 →
      (s:ℤ) < (r.path i.castSucc).1 ∧ (r.path i.castSucc).1 < 2*(s:ℤ) := by
    intro he
    have H := r.index_x (i := i.castSucc)
    by_contra! h
    have hNum : (0:ℤ) < s := by exact_mod_cast hs
    have h₀ : (r.path i.castSucc).1 = (s:ℤ) ∨ (r.path i.castSucc).1 = 2*(s:ℤ) := by omega
    have h₁ := r.sideOnly i.castSucc h₀
    have h₂ := r.sideOnly i.succ (he ▸ h₀)
    have h₂' : i.succ ≠ 0 := Fin.succ_ne_zero _
    have h₁' : i.castSucc ≠ Fin.last (r.length+1) := by
      intro h; have hh := i.isLt; have := congrArg Fin.val h; simp at this; omega
    have heA := h₁.resolve_right h₁'
    have heB := h₂.resolve_left h₂'
    rw [heA,heB,r.left,r.right] at he
    omega
  rcases oriented_edge_cells (r.edge i) with e|e|e|e
  · exact e.inBand_of_endpoint_bounds r.index_x r.index_x hV
  · exact (e.inBand_of_endpoint_bounds r.index_x r.index_x hV).symm
  · exact e.inBand_of_endpoint_bounds r.index_x r.index_x (fun hh => hh ▸ hV hh.symm)
  · exact (e.inBand_of_endpoint_bounds r.index_x r.index_x (fun hh => hh ▸ hV hh.symm)).symm

theorem primalDart_start_only {b : Site} (h : r.PrimalDart (r.path 0) b) :
    b = r.path (0 : Fin (r.length+1)).succ := by
  obtain ⟨i,hi|hi⟩ := h
  · have eq : i = 0 := Fin.ext (congrArg Fin.val (r.simple hi.1)).symm
    rw [← eq]; exact hi.2
  · have eq := congrArg Fin.val (r.simple hi.2)
    simp at eq

theorem primalDart_mid_only (i : Fin r.length) {x : Site}
    (h : r.PrimalDart (r.path i.succ.castSucc) x) :
    x = r.path i.castSucc.castSucc ∨ x = r.path i.succ.succ := by
  obtain ⟨j,hj|hj⟩ := h
  · have hh := congrArg Fin.val (r.simple hj.1)
    have eq : j.succ = i.succ.succ := Fin.ext (by simp at hh ⊢; omega)
    exact Or.inr (hj.2.trans (congrArg r.path eq))
  · have hh := congrArg Fin.val (r.simple hj.2)
    have eq : j.castSucc = i.castSucc.castSucc := Fin.ext (by simp at hh ⊢; omega)
    exact Or.inl (hj.1.trans (congrArg r.path eq))

theorem joined_adjacent_left_right (i : Fin r.length) :
    JoinedIn (exteriorBand s ∩ r.traceᶜ)
      (leftCell (r.edge i.castSucc)).barycenter (leftCell (r.edge i.succ)).barycenter ∧
    JoinedIn (exteriorBand s ∩ r.traceᶜ)
      (rightCell (r.edge i.castSucc)).barycenter (rightCell (r.edge i.succ)).barycenter := by
  let q := r.path i.succ.castSucc
  let a := r.path i.castSucc.castSucc
  let b := r.path i.succ.succ
  have e₁ : adjacent a q := by simpa only [a,q,Fin.castSucc_succ] using r.edge i.castSucc
  have e₂ : adjacent q b := r.edge i.succ
  let h := direction (adjacent_symm e₁)
  let k := direction e₂
  have hn : h ≠ k := by
    intro eq
    have hh : starRay q h = a := direction_ray (adjacent_symm e₁)
    have hk : starRay q k = b := direction_ray e₂
    have he := r.simple (hh.symm.trans ((congrArg (starRay q) eq).trans hk))
    have hval := congrArg Fin.val he
    simp at hval
    omega
  have hBand (j : Fin 6) : inBand s (star q j) := by
    have hqi := r.strict_index_x (i := i.succ.castSucc)
      (by intro h; have := congrArg Fin.val h; simp at this)
      (by intro h; have hh := i.isLt; have := congrArg Fin.val h; simp at this; omega)
    exact star_inBand_of_strict hqi.1 hqi.2 j
  have hhop (j : Fin 6) (hj₁ : j ≠ h) (hj₂ : j ≠ k) :
      JoinedIn (exteriorBand s ∩ r.traceᶜ) (star q j).barycenter (star q (j+1)).barycenter := by
    have hn' : ¬r.PrimalDart q (starRay q j) := by
      intro h'
      rcases r.primalDart_mid_only i h' with ha|hb
      · exact hj₁ (starRay_injective q (ha.trans (direction_ray (adjacent_symm e₁)).symm))
      · exact hj₂ (starRay_injective q (hb.trans (direction_ray e₂).symm))
    rcases star_side_cases q j with e|e|e|e
    · exact r.joined_cells_of_missing_dart (hBand j) (hBand (j+1)) e hn'
    · exact (r.joined_cells_of_missing_dart (hBand (j+1)) (hBand j) e hn').symm
    · exact r.joined_cells_of_missing_dart (hBand j) (hBand (j+1)) e (mt r.primalDart_symm.mp hn')
    · exact (r.joined_cells_of_missing_dart (hBand (j+1)) (hBand j) e (mt r.primalDart_symm.mp hn')).symm
  have hm (j : Fin 6) : (star q j).barycenter ∈ exteriorBand s ∩ r.traceᶜ :=
    ⟨region_subset_band (hBand j) (strictRegion_subset_region _ (barycenter_strict _)),
      r.strict_region_avoids_trace _ (barycenter_strict _)⟩
  have hh := join_star_around_two (fun j => (star q j).barycenter) hm hn hhop
  change JoinedIn _ (leftCell e₁).barycenter (leftCell e₂).barycenter ∧
    JoinedIn _ (rightCell e₁).barycenter (rightCell e₂).barycenter
  rw [← rightCell_reverse e₁,← leftCell_reverse e₁]
  exact hh

end RectangleCrossing

end
end KiwiLean.R404.Triangular
