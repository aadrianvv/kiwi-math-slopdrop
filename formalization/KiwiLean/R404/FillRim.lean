import KiwiLean.R404.MixAnnularScale

/-! # The rim connectivity of two valid fillings is identical

Without an extra annular channel, every passage belongs to one of the
four sectors. Two passages then connect either in the annulus itself
or through the colour of the marked site. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {w u v : Config} {i j x y : Site} {r b s t : ℕ} {a : Bool}
open Fan

def palette (s : ℕ) (u : Config) (a : Bool) :=
  {z : Site | z ∈ boxAround 0 s ∧ u z = a}

theorem shell_in : shellSites r s u a ⊆ palette s u a :=
  fun _ h => ⟨h.1.1,h.1.2.2⟩

theorem reach_or_pass (wide : r+1 < s) (hx : latticeDist 0 x = s)
    (path : Walk (palette s u a) x y) :
    Walk (shellSites r s u a) x y ∨ ∃ P : Passage u r s a, P.tip = x := by
  let X := (boxAround 0 r)ᶜ
  have far : x ∈ X := (show r < latticeDist 0 x by omega).not_ge
  have sub : palette s u a ∩ X ⊆ shellSites r s u a := by
    intro z hz
    refine ⟨⟨hz.1.1,?_,hz.1.2⟩,hz.2⟩
    rintro rfl
    exact hz.2 (by simp [boxAround,latticeDist_self])
  rcases path.stay_or_first_exit far with full|⟨z,k,p,edge,_,inside⟩
  · exact Or.inl (full.mono sub)
  have low : latticeDist 0 k ≤ r := not_not.mp inside
  have high : ¬latticeDist 0 z ≤ r := p.target_mem.2
  have step := (latticeDist_triangle 0 k z).trans
    (Nat.add_le_add (le_refl _) (adjacent_latticeDist_le_one (adjacent_symm edge)))
  exact Or.inr ⟨⟨z,x,by omega,hx,(p.mono sub).symm⟩,rfl⟩

theorem passage_center {A : Rooted u s} (F : Fan r s A) (ok : safe u r s)
    (P : Passage u r s a) (center : u 0 = a) : Walk (palette s u a) P.tip 0 := by
  obtain ⟨i,col,link⟩ := channels F P ok
  have trace : Walk (patchSites s u a) (root A i) (F.port i).entry := by
    rw [col];exact F.rooted i
  have sub : patchSites s u a ⊆ palette s u a := fun _ h => ⟨h.1,h.2.2⟩
  exact ((P.trace.symm.trans link).mono shell_in |>.trans (trace.symm.mono sub)).tail
    (adjacent_symm (neighbor_adjacent _)) ⟨by simp [boxAround,latticeDist_self],center⟩

theorem passage_away {A : Rooted u s} (F : Fan r s A) (ok : safe u r s)
    (P Q : Passage u r s a) (center : u 0 ≠ a)
    (path : Walk (palette s u a) P.tip Q.tip) :
    Walk (shellSites r s u a) P.tip Q.tip := by
  obtain ⟨i,ci,l⟩ := channels F P ok
  obtain ⟨j,cj,k⟩ := channels F Q ok
  have sub : palette s u a ⊆ patchSites s u a := fun z h =>
    ⟨h.1,fun e => center (e ▸ h.2),h.2⟩
  have pi : Walk (patchSites s u a) (root A i) (F.port i).entry := by
    rw [ci];exact F.rooted i
  have pj : Walk (patchSites s u a) (root A j) (F.port j).entry := by
    rw [cj];exact F.rooted j
  have same : i = j := by
    have link := (l.symm.trans P.trace).mono sdiff_subset
    have link' := (Q.trace.symm.trans k).mono sdiff_subset
    have route := (((pi.trans link).trans (path.mono sub)).trans link').trans pj.symm
    by_contra ne
    exact opposite_clusters A ne (ci.symm.trans cj) (by unfold c at ci; rw [← ci];exact route)
  subst j
  exact ((P.trace.symm.trans l).trans k.symm).trans Q.trace

def movePass (P : Passage u r s a) (same : EqOn u v (boxAround 0 r)ᶜ) : Passage v r s a :=
  ⟨P.entry,P.tip,P.near,P.far,P.trace.mono (widen le_rfl le_rfl same _)⟩

theorem rim_move (wide : r+1 < s) (same : EqOn u v (boxAround 0 r)ᶜ)
    (hub : u 0 = v 0) (left : physicalArms 0 s u) (right : physicalArms 0 s v)
    (free : safe u r s) (clear : safe v r s)
    (hx : latticeDist 0 x = s) (hy : latticeDist 0 y = s)
    (path : Walk (palette s u a) x y) : Walk (palette s v a) x y := by
  have shift : shellSites r s u a ⊆ palette s v a :=
    (widen le_rfl le_rfl same _).trans shell_in
  rcases reach_or_pass wide hx path with stay|⟨P,rfl⟩
  · exact stay.mono shift
  rcases reach_or_pass wide hy path.symm with stay|⟨Q,rfl⟩
  · exact stay.symm.mono shift
  by_cases col : u 0 = a
  · obtain ⟨A,loc⟩ := (at_origin ..).mp right
    obtain ⟨F⟩ := make_fan wide A loc
    have yes := hub.symm.trans col
    exact (passage_center F clear (movePass P same) yes).trans
      (passage_center F clear (movePass Q same) yes).symm
  obtain ⟨A,loc⟩ := (at_origin ..).mp left
  obtain ⟨F⟩ := make_fan wide A loc
  exact (passage_away F free P Q col path).mono shift

#print axioms rim_move
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
