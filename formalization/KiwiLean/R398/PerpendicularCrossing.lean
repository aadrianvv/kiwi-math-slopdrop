import KiwiLean.R398.CrosscutSeparation
import KiwiLean.R404.TriangularClosedCrossingBlocks
import KiwiLean.R404.TriangularGridOrient

/-! Perpendicular crossings meet at a lattice vertex. The two
vertices supplied on the bottom and left are still connected to
the meeting point inside their own permitted subgraphs. -/

namespace KiwiLean.R404.Triangular

open Set
open scoped Classical
noncomputable section

def axisRectangle (x y : ℤ) (w h : ℕ) : Set Site :=
  Icc x (x+(w:ℤ)) ×ˢ Icc y (y+(h:ℤ))

theorem axisRectangle_finite (x y : ℤ) (w h : ℕ) :
    (axisRectangle x y w h).Finite :=
  (finite_Icc _ _).prod (finite_Icc _ _)

private theorem perpendicular_walks_meet_short {w h : ℕ} (hw : 0 < w) (hh : h ≤ 3*w)
    {x₀ y₀ : ℤ} {A B : Set Site}
    (hA : A ⊆ axisRectangle x₀ y₀ w h) (hB : B ⊆ axisRectangle x₀ y₀ w h)
    {l r b t : Site} (hL : l.1 = x₀) (hR : r.1 = x₀+(w:ℤ))
    (hD : b.2 = y₀) (hU : t.2 = y₀+(h:ℤ)) (p : Walk A l r) (q : Walk B b t) :
    ∃ c : Site, Walk A l c ∧ Walk B b c := by
  by_contra! hno
  let d : Site := ((w:ℤ)-x₀,-y₀)
  let A' := (fun z : Site => d+z) '' {z | Walk A l z}
  let B' := (fun z : Site => d+z) '' {z | Walk B b z}
  let V : Set Site := {z | (w:ℤ) ≤ z.1 ∧ z.1 ≤ 2*(w:ℤ) ∧ (z.2 < 0 ∨ (h:ℤ) < z.2)}
  let Q := B' ∪ V
  have translated {z : Site} (hz : z ∈ axisRectangle x₀ y₀ w h) :
      ((w:ℤ) ≤ (d+z).1 ∧ (d+z).1 ≤ 2*(w:ℤ)) ∧ (0 ≤ (d+z).2 ∧ (d+z).2 ≤ (h:ℤ)) := by
    rcases hz with ⟨⟨hx₁,hx₂⟩,⟨hy₁,hy₂⟩⟩
    change x₀ ≤ z.1 at hx₁
    change z.1 ≤ x₀+(w:ℤ) at hx₂
    change y₀ ≤ z.2 at hy₁
    change z.2 ≤ y₀+(h:ℤ) at hy₂
    change (((w:ℤ) ≤ (w:ℤ)-x₀+z.1) ∧ (w:ℤ)-x₀+z.1 ≤ 2*(w:ℤ)) ∧
      (0 ≤ -y₀+z.2 ∧ -y₀+z.2 ≤ (h:ℤ))
    omega
  have p' : Walk A' (d+l) (d+r) :=
    (p.restrict_of_component (V := {z | Walk A l z}) (fun _ hz => hz)).add_left d
      (fun z hz => mem_image_of_mem (fun v => d+v) hz.2)
  have q' : Walk B' (d+b) (d+t) :=
    (q.restrict_of_component (V := {z | Walk B b z}) (fun _ hz => hz)).add_left d
      (fun z hz => mem_image_of_mem (fun v => d+v) hz.2)
  have hRect : A' ⊆ attachmentRectangle w := by
    rintro z ⟨v,hv,rfl⟩
    have H := translated (hA (Walk.target_mem (show Walk A l v from hv)))
    have hh' : (h:ℤ) ≤ 3*(w:ℤ) := by exact_mod_cast hh
    exact ⟨H.1,by
      change -(3*(w:ℤ)) ≤ (d+v).2 ∧ (d+v).2 ≤ 3*(w:ℤ)
      omega⟩
  have dl : (d+l).1 = (w:ℤ) := by change (w:ℤ)-x₀+l.1 = _; omega
  have dr : (d+r).1 = 2*(w:ℤ) := by change (w:ℤ)-x₀+r.1 = _; omega
  obtain ⟨s,hs⟩ := RectangleCrossing.exists_vertices_subset_of_walk hRect hw dl dr p'
  have hu (z : Site) (hz : z ∈ s.vertices) :
      0 ≤ z.2 ∧ z.2 ≤ (h:ℤ) := by
    obtain ⟨v,hv,rfl⟩ := hs hz
    exact (translated (hA (Walk.target_mem (show Walk A l v from hv)))).2
  have hDisj : Disjoint Q s.vertices := Set.disjoint_left.mpr (by
    intro z hz hsz
    rcases hz with hz|hz
    · obtain ⟨a,ha,eA⟩ := hs hsz
      obtain ⟨b',hb',eB⟩ := hz
      have e : a = b' := add_left_cancel (eA.trans eB.symm)
      exact hno a ha (e.symm ▸ hb')
    · exact hz.2.2.elim (not_lt_of_ge (hu z hsz).1) (not_lt_of_ge (hu z hsz).2))
  have hBand (z : Site) (hz : z ∈ Q) : sitePoint z ∈ RectangleCrossing.exteriorBand w := by
    have hZ : (w:ℤ) ≤ z.1 ∧ z.1 ≤ 2*(w:ℤ) := by
      rcases hz with hz|hz
      · obtain ⟨v,hv,rfl⟩ := hz
        exact (translated (hB (Walk.target_mem (show Walk B b v from hv)))).1
      · exact ⟨hz.1,hz.2.1⟩
    change (w:ℝ) ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ 2*(w:ℝ)
    exact_mod_cast hZ
  let lo : ℤ := -(3*(w:ℤ))-1
  let hi : ℤ := 3*(w:ℤ)+1
  let bot : Site := ((d+b).1,lo)
  let top : Site := ((d+t).1,hi)
  have db : (d+b).2 = 0 := by change -y₀+b.2=0; omega
  have dt : (d+t).2 = (h:ℤ) := by change -y₀+t.2= (h:ℤ); omega
  have hlo : lo ≤ 0 := by dsimp [lo]; omega
  have hhi : (h:ℤ) ≤ hi := by dsimp [hi]; omega
  have low : Walk Q bot (d+b) := by
    have H : Walk ({(d+b).1} ×ˢ Icc lo 0 : Set Site) bot ((d+b).1,0) :=
      walk_integer_column (mem_singleton _) ⟨le_rfl,hlo⟩ ⟨hlo,le_rfl⟩
    rw [show (((d+b).1,0):Site) = d+b by exact Prod.ext rfl db.symm] at H
    apply H.mono
    intro z hz
    have hz₁ : z.1 = (d+b).1 := hz.1
    have hz₂ : z.2 ≤ 0 := hz.2.2
    by_cases e : z.2 = 0
    · have eq : z = d+b := Prod.ext hz₁ (e.trans db.symm)
      exact Or.inl (eq.symm ▸ q'.1)
    · have HZ := (translated (hB q.1)).1
      exact Or.inr ⟨hz₁.symm ▸ HZ.1,hz₁.symm ▸ HZ.2,Or.inl (lt_of_le_of_ne hz₂ e)⟩
  have high : Walk Q (d+t) top := by
    have H : Walk ({(d+t).1} ×ˢ Icc (h:ℤ) hi : Set Site) ((d+t).1,(h:ℤ)) top :=
      walk_integer_column (mem_singleton _) ⟨le_rfl,hhi⟩ ⟨hhi,le_rfl⟩
    rw [show (((d+t).1,(h:ℤ)):Site) = d+t by exact Prod.ext rfl dt.symm] at H
    apply H.mono
    intro z hz
    have hz₁ : z.1 = (d+t).1 := hz.1
    have hz₂ : (h:ℤ) ≤ z.2 := hz.2.1
    by_cases e : z.2 = (h:ℤ)
    · have eq : z = d+t := Prod.ext hz₁ (e.trans dt.symm)
      exact Or.inl (eq.symm ▸ q'.target_mem)
    · have HZ := (translated (hB q.target_mem)).1
      exact Or.inr ⟨hz₁.symm ▸ HZ.1,hz₁.symm ▸ HZ.2,Or.inr (lt_of_le_of_ne hz₂ (Ne.symm e))⟩
  have joined := s.joinedIn_of_disjoint_walk hBand hDisj
    (low.trans ((q'.mono subset_union_left).trans high))
  have below : (sitePoint bot).2 < -(3*(w:ℝ)) := by
    change ((-(3*(w:ℤ))-1:ℤ):ℝ) < _
    push_cast
    linarith
  have above : 3*(w:ℝ) < (sitePoint top).2 := by
    change 3*(w:ℝ) < ((3*(w:ℤ)+1:ℤ):ℝ)
    push_cast
    linarith
  exact Set.disjoint_left.mp s.upper_lower_disjoint
    (show sitePoint bot ∈ s.upperPlane from ⟨_,above,joined⟩)
    (show sitePoint bot ∈ s.lowerPlane from ⟨_,below,JoinedIn.refl joined.source_mem⟩)

/-- Left-right and bottom-top triangular-lattice walks in a common
axis-coordinate rectangle have a common reachable vertex. -/
theorem perpendicular_walks_meet {w h : ℕ} (hw : 0 < w)
    {x₀ y₀ : ℤ} {A B : Set Site}
    (hA : A ⊆ axisRectangle x₀ y₀ w h) (hB : B ⊆ axisRectangle x₀ y₀ w h)
    {l r b t : Site} (hL : l.1 = x₀) (hR : r.1 = x₀+(w:ℤ))
    (hD : b.2 = y₀) (hU : t.2 = y₀+(h:ℤ)) (p : Walk A l r) (q : Walk B b t) :
    ∃ c : Site, Walk A l c ∧ Walk B b c := by
  by_cases hh : h ≤ 3*w
  · exact perpendicular_walks_meet_short hw hh hA hB hL hR hD hU p q
  · let swap := orientSite true false
    have orient_rect {S : Set Site} (hs : S ⊆ axisRectangle x₀ y₀ w h) :
        swap '' S ⊆ axisRectangle y₀ x₀ h w := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hs hz).2,(hs hz).1⟩
    have p' : Walk (swap '' A) (swap l) (swap r) := p.orient_of_mapsTo true false
      (fun _ hz => mem_image_of_mem swap hz)
    have q' : Walk (swap '' B) (swap b) (swap t) := q.orient_of_mapsTo true false
      (fun _ hz => mem_image_of_mem swap hz)
    obtain ⟨z,zu,zv⟩ := perpendicular_walks_meet_short (by omega : 0 < h) (by omega : w ≤ 3*h)
      (orient_rect hB) (orient_rect hA) hD hU hL hR q' p'
    have rev {S : Set Site} : Set.MapsTo swap (swap '' S) S := by
      rintro _ ⟨v,hv,rfl⟩
      exact (orientSite_involutive true false v).symm ▸ hv
    refine ⟨swap z,?_,?_⟩
    · simpa only [swap,orientSite_involutive true false l] using zv.orient_of_mapsTo true false rev
    · simpa only [swap,orientSite_involutive true false b] using zu.orient_of_mapsTo true false rev

#print axioms perpendicular_walks_meet

end
end KiwiLean.R404.Triangular

