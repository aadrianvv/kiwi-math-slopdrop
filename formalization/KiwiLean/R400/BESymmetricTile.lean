import KiwiLean.R400.BESheetFolding

/-!
# Uniform inverse sections from a symmetric copy of the BE tile

The inverse coordinate on the closed-sided tile is real on its three
walls. A crossing sheet therefore pastes continuously with its conjugate.
The target ball can be chosen independently of the starting preimage.
-/

namespace KiwiLean.R400.BESymmetricTile

open Set Metric Complex Function
open BEWallReflection ReflectedSlit ThetaSlitBridge ThetaLambdaCovering BESheetFolding
open scoped ComplexConjugate

noncomputable section

/-- A realization of the upper tile and its mirror. The map g is the
inverse chart on the tile, not a local inverse of f. -/
structure Coordinates (D : Set ℂ) (f g : ℂ → ℂ) : Prop where
  domain : MapsTo conj D D
  symmetric : ∀ z ∈ D, f (conj z) = conj (f z)
  cont : ContinuousOn g tile
  maps : MapsTo g tile D
  wall : ∀ w ∈ slitSide, conj (g w) = g w
  value : ∀ w ∈ tile, f (g w) = thetaUpperModularData.value w
  exhaust : ∀ z ∈ D, ∃ w ∈ tile, z = g w ∨ z = conj (g w)

private theorem paste {U : Set ℂ} {d : ℂ → ℝ} {a b : ℂ → ℂ}
    (cd : ContinuousOn d U) (ca : ContinuousOn a (U ∩ {z | 0 ≤ d z}))
    (cb : ContinuousOn b (U ∩ {z | d z ≤ 0}))
    (agree : ∀ z ∈ U, d z = 0 → a z = b z) :
    ContinuousOn (fun z => if 0 ≤ d z then a z else b z) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let v : U → ℝ := U.domRestrict d
  have cv : Continuous v := continuousOn_iff_continuous_domRestrict.mp cd
  have hpos : IsClosed {z : U | 0 ≤ v z} := isClosed_le continuous_const cv
  have hneg : closure {z : U | ¬ 0 ≤ v z} ⊆ {z : U | v z ≤ 0} :=
    closure_minimal (fun _ hz => (lt_of_not_ge hz).le) (isClosed_le cv continuous_const)
  apply continuousOn_univ.mp
  change ContinuousOn (fun z : U => if 0 ≤ v z then a z else b z) univ
  apply ContinuousOn.if
  · intro z hz
    exact agree _ z.2 (frontier_le_subset_eq continuous_const cv hz.2).symm
  · apply ca.comp continuous_subtype_val.continuousOn
    intro z hz
    exact ⟨z.2, (hpos.closure_eq ▸ hz.2 : z ∈ {z : U | 0 ≤ v z})⟩
  · exact cb.comp continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hneg hz.2⟩

variable {D : Set ℂ} {f g : ℂ → ℂ} (c : Coordinates D f g)
include c

theorem Coordinates.upper_section {U : Set ℂ} (u : Patch U)
    {w : ℂ} (hw : w ∈ tile) (base : f (g w) ∈ U) :
    ∃ s : ℂ → ℂ, ContinuousOn s U ∧ MapsTo s U D ∧
      (∀ y ∈ U, f (s y) = y) ∧ s (f (g w)) = g w := by
  rw [c.value w hw] at base ⊢
  obtain ⟨S, p, initial⟩ := u.lift hw.1 base
  have inside : S (thetaUpperModularData.value w) ∈ tile := initial.symm ▸ hw
  rcases p.fold u base inside with all | ⟨i, sym, pos, neg, onWall⟩
  · refine ⟨g ∘ S, c.cont.comp p.cont all, c.maps.comp all, ?_, congrArg g initial⟩
    exact fun y hy => (c.value _ (all hy)).trans (p.value y hy)
  · let d (z : ℂ) := side i (S z)
    let s (z : ℂ) := if 0 ≤ d z then g (S z) else conj (g (S (conj z)))
    have upper : MapsTo S (U ∩ {z | 0 ≤ d z}) tile := fun _ hz => pos _ hz.1 hz.2
    have lower : MapsTo (S ∘ conj) (U ∩ {z | d z ≤ 0}) tile := fun _ hz => neg _ hz.1 hz.2
    have agree (y : ℂ) (hy : y ∈ U) (eq : d y = 0) : g (S y) = conj (g (S (conj y))) := by
      obtain ⟨real, wall⟩ := onWall y hy eq
      rw [real, c.wall _ wall]
    have cont : ContinuousOn s U :=
      paste ((side_cont i).comp p.cont p.upper)
        (c.cont.comp (p.cont.mono inter_subset_left) upper)
        (Complex.continuous_conj.comp_continuousOn
          (c.cont.comp ((p.cont.comp Complex.continuous_conj.continuousOn sym).mono inter_subset_left)
            lower)) agree
    refine ⟨s, cont, ?_, ?_, ?_⟩
    · intro y hy
      unfold s
      split
      · next h => exact c.maps (pos _ hy h)
      · next h => exact c.domain (c.maps (neg _ hy (lt_of_not_ge h).le))
    · intro y hy
      unfold s
      split
      · next h => exact (c.value _ (pos _ hy h)).trans (p.value y hy)
      · next h =>
          have hl := neg _ hy (lt_of_not_ge h).le
          rw [c.symmetric _ (c.maps hl), c.value _ hl, p.value _ (sym hy), conj_conj]
    · unfold s
      rw [ite_eq_left (show 0 ≤ d (thetaUpperModularData.value w) from inside.2 i), initial]

omit c in
private theorem conjugate_ball {y : ℂ} {r : ℝ} :
    MapsTo conj (ball y r) (ball (conj y) r) := by
  intro z hz
  rwa [mem_ball, dist_conj_conj, ← mem_ball]

omit c in
private theorem patch_conjugate {y : ℂ} {r : ℝ} (p : Patch (ball y r)) :
    Patch (ball (conj y) r) := by
  have back : MapsTo conj (ball (conj y) r) (ball y r) := by
    simpa only [conj_conj] using (conjugate_ball (y := conj y) (r := r))
  refine ⟨isOpen_ball, convex_ball _ _, ?_, ?_⟩
  · intro z hz
    have pz := p.avoids _ (back hz)
    constructor
    · intro e; exact pz.1 (by simp [e])
    · intro e; exact pz.2 (by simp [e])
  · intro z hz real w hw
    have sym := p.symmetric _ (back hz) (by rw [conj_conj, real])
    have h := sym (back hw)
    rw [conj_conj] at h
    exact conjugate_ball h

omit c in
private theorem exists_patch {y : ℂ} (hy : y ≠ 0 ∧ y ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ Patch (ball y r) := by
  by_cases real : conj y = y
  · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp punctured_open y hy
    refine ⟨r, hr, isOpen_ball, convex_ball _ _, fun _ hz => h hz, ?_⟩
    intro _ _ _
    simpa only [real] using (conjugate_ball (y := y) (r := r))
  · have op : IsOpen {z : ℂ | conj z ≠ z} := isOpen_ne_fun continuous_conj continuous_id
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp (punctured_open.inter op) y ⟨hy, real⟩
    exact ⟨r, hr, isOpen_ball, convex_ball _ _, fun _ hz => (h hz).1,
      fun _ hz eq => ((h hz).2 eq).elim⟩

/-- A single target ball works for all sheets above it, including both
sides of the reflected seam. -/
theorem Coordinates.uniform_sections {y : ℂ} (hy : y ≠ 0 ∧ y ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ Patch (ball y r) ∧
      ∀ x ∈ D, f x ∈ ball y r → ∃ s : ℂ → ℂ, ContinuousOn s (ball y r) ∧
        MapsTo s (ball y r) D ∧ (∀ z ∈ ball y r, f (s z) = z) ∧ s (f x) = x := by
  obtain ⟨r, hr, p⟩ := exists_patch hy
  refine ⟨r, hr, p, ?_⟩
  intro x hx base
  obtain ⟨w, hw, eq | eq⟩ := c.exhaust x hx
  · subst x
    exact c.upper_section p hw base
  · subst x
    rw [c.symmetric _ (c.maps hw)] at base ⊢
    have b := conjugate_ball base
    rw [conj_conj] at b
    obtain ⟨s, cont, maps, proj, start⟩ := c.upper_section (patch_conjugate p) hw b
    refine ⟨fun z => conj (s (conj z)),
      continuous_conj.comp_continuousOn (cont.comp continuous_conj.continuousOn conjugate_ball),
      fun z hz => c.domain (maps (conjugate_ball hz)), ?_, ?_⟩
    · intro z hz
      rw [c.symmetric _ (maps (conjugate_ball hz)), proj _ (conjugate_ball hz), conj_conj]
    · simp only [conj_conj, start]

end
end KiwiLean.R400.BESymmetricTile
