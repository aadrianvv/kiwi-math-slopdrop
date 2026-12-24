import KiwiLean.R398.SegmentWalk
import KiwiLean.R398.DiameterCylinder
import KiwiLean.R398.ArmDomain

/-! Digitized polygons: the origin component of the weak projection
constraints. The component has no bounded complementary components.
Boundary arms in these components sandwich the strict unrestricted
polygon-hit event with a two-unit change in thresholds. -/

namespace KiwiLean.R398

open Set Real
open KiwiLean.R404.Triangular
noncomputable section

def centerCuts (n : ℕ) (u : Dir n → ℝ) : Set Site :=
  {s | ∀ i, project (angle n i) (equilateral s) ≤ u i}

def polygonDomain (n : ℕ) (u : Dir n → ℝ) : Set Site :=
  {s | Walk (centerCuts n u) 0 s}

theorem polygonDomain_subset (n : ℕ) (u : Dir n → ℝ) : polygonDomain n u ⊆ centerCuts n u :=
  fun _ h => Walk.target_mem h

theorem zero_mem_polygonDomain {n : ℕ} {u : Dir n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    0 ∈ polygonDomain n u := by
  apply Walk.refl
  intro i
  simpa only [equilateral_zero,project_zero] using hu i

theorem walk_polygonDomain {n : ℕ} {u : Dir n → ℝ} {s : Site} (hs : s ∈ polygonDomain n u) :
    Walk (polygonDomain n u) 0 s := by
  have hw : Walk (centerCuts n u) 0 s := hs
  have h := hw.restrict_of_component (V := polygonDomain n u) (fun _ hz => hz)
  exact h.mono inter_subset_right

theorem projectsClose {n : ℕ} (i : Dir n) (x y : Plane) :
    project (angle n i) x-project (angle n i) y ≤ ‖x-y‖ := by
  rw [← project_sub]
  exact project_le_norm _ _

theorem interior_center_mem_polygonDomain {n : ℕ} {u : Dir n → ℝ}
    (hu : ∀ i, 3 ≤ u i) {s : Site} (hs : ∀ i, project (angle n i) (equilateral s) ≤ u i-3) :
    s ∈ polygonDomain n u := by
  apply (segmentWalk s).mono
  rintro z ⟨t,ht,hd⟩ i
  have hh := projectsClose i (equilateral z) (t • equilateral s)
  rw [project_smul] at hh
  have hx : t * project (angle n i) (equilateral s) ≤ u i-3 := by
    calc
      _ ≤ t*(u i-3) := mul_le_mul_of_nonneg_left (hs i) ht.1
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 (by linarith [hu i])
  linarith

theorem equilateral_neg (s : Site) : equilateral (-s) = -equilateral s := by
  have h := equilateral_add s (-s)
  rw [add_neg_cancel,equilateral_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem project_neg (θ : ℝ) (x : Plane) : project θ (-x) = -project θ x := by
  simpa only [zero_sub,project_zero] using project_sub θ 0 x

private def axis (s : Site) : Prop :=
  |s.1| = 1 ∧ s.2 = 0 ∨ s.1 = 0 ∧ |s.2| = 1

private theorem adjacent_axis_add (s : Site) {z : Site} (hz : axis z) : adjacent s (s+z) := by
  rcases s with ⟨x,y⟩
  rcases z with ⟨u,v⟩
  rcases hz with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · change |u|=1 at hu
    change v=0 at hv
    exact Or.inl ⟨by change |x+u-x|=1; simpa using hu,by change y+v=y; simp [hv]⟩
  · change u=0 at hu
    change |v|=1 at hv
    exact Or.inr (Or.inl ⟨by change x+u=x; simp [hu],by change |y+v-y|=1; simpa using hv⟩)

private theorem exists_project_axis_pos (θ : ℝ) :
    ∃ z : Site, axis z ∧ 0 < project θ (equilateral z) := by
  by_cases hx : 0 < cos θ
  · exact ⟨(1,0),by norm_num [axis],by simpa [project_coords,equilateral]⟩
  · by_cases hx' : cos θ < 0
    · refine ⟨-(1,0),by norm_num [axis],?_⟩
      rw [equilateral_neg,project_neg]
      simpa [project_coords,equilateral] using neg_pos.mpr hx'
    · have hcos : cos θ = 0 := le_antisymm (le_of_not_gt hx) (le_of_not_gt hx')
      have hsin : sin θ^2 = 1 := by simpa [hcos] using cos_sq_add_sin_sq θ
      have hsr : 0 < sqrt 3 := sqrt_pos.2 (by norm_num)
      have proj : project θ (equilateral (0,1)) = sin θ * (sqrt 3/2) := by
        simp [project_coords,equilateral,hcos]
      rcases lt_or_ge (0:ℝ) (sin θ) with hp | hm
      · exact ⟨(0,1),by norm_num [axis],by rw [proj]; positivity⟩
      · refine ⟨-(0,1),by norm_num [axis],?_⟩
        rw [equilateral_neg,project_neg,proj,← neg_mul]
        have hn : 0 < -sin θ := by
          have hne : sin θ ≠ 0 := by intro hh; rw [hh] at hsin; norm_num at hsin
          exact neg_pos.mpr (lt_of_le_of_ne hm hne)
        positivity

private theorem walk_ray {n : ℕ} {u : Dir n → ℝ} (i : Dir n) {x : Site}
    (hx : u i < project (angle n i) (equilateral x)) (R : ℝ) :
    ∃ y, Walk (centerCuts n u)ᶜ x y ∧ R < euclideanRadius y := by
  obtain ⟨z,hz,hp⟩ := exists_project_axis_pos (angle n i)
  let a : ℕ → Site := Nat.rec x (fun _ s => s+z)
  let p := project (angle n i) (equilateral z)
  have he (j : ℕ) : project (angle n i) (equilateral (a j)) =
      project (angle n i) (equilateral x)+(j:ℝ)*p := by
    induction j with
    | zero => simp [a]
    | succ j ih =>
      change project (angle n i) (equilateral (a j+z)) = _
      rw [equilateral_add,project_add,ih,Nat.cast_succ]
      change _ + p = _
      ring
  have ha (j : ℕ) : a j ∉ centerCuts n u := by
    intro hm
    have hh := hm i
    rw [he] at hh
    have := mul_nonneg (show (0:ℝ) ≤ j by positivity) hp.le
    linarith
  have hw (j : ℕ) : Walk (centerCuts n u)ᶜ x (a j) := by
    induction j with
    | zero => exact Walk.refl (ha 0)
    | succ j ih => exact ih.tail (adjacent_axis_add (a j) hz) (ha (j+1))
  obtain ⟨j,hj⟩ := exists_nat_gt ((R-project (angle n i) (equilateral x))/p)
  refine ⟨a j,hw j,?_⟩
  apply lt_of_lt_of_le _ (project_le_norm (angle n i) (equilateral (a j)))
  rw [he]
  have hmul := (div_lt_iff₀ hp).1 hj
  linarith

theorem walk_exit {U : Set Site} {x y : Site} (hw : Walk univ x y) (hx : x ∈ U) (hy : y ∉ U) :
    ∃ v, Walk U x v ∧ ∃ w ∉ U, adjacent v w := by
  have stopped (z : Site) (h : Walk univ x z) :
      (∃ v, Walk U x v ∧ ∃ w ∉ U, adjacent v w) ∨ Walk U x z := by
    obtain ⟨_,h⟩ := h
    induction h with
    | refl => exact Or.inr (Walk.refl hx)
    | @tail v w _ he ih =>
      rcases ih with H | hprev
      · exact Or.inl H
      · by_cases hw : w ∈ U
        · exact Or.inr (hprev.tail he.1 hw)
        · exact Or.inl ⟨v,hprev,w,hw,he.1⟩
  exact (stopped y hw).resolve_right (fun h => hy h.target_mem)

theorem polygonDomain_escape {n : ℕ} {u : Dir n → ℝ} (hu : ∀ i, 0 ≤ u i)
    {x : Site} (hx : x ∉ polygonDomain n u) (R : ℝ) :
    ∃ y, Walk (polygonDomain n u)ᶜ x y ∧ R < euclideanRadius y := by
  have start : Walk univ x 0 := Arm.walk_reverse ((segmentWalk x).mono (subset_univ _))
  obtain ⟨v,hv,w,hw,adj⟩ := walk_exit (U := (polygonDomain n u)ᶜ) start hx
    (by simpa only [mem_compl_iff,not_not] using zero_mem_polygonDomain hu)
  have hw' : w ∈ polygonDomain n u := by simpa only [mem_compl_iff,not_not] using hw
  have hvcut : v ∉ centerCuts n u := by
    intro hc
    exact hv.target_mem ((show Walk (centerCuts n u) 0 w from hw').tail (adjacent_symm adj) hc)
  change ¬∀ i, project (angle n i) (equilateral v) ≤ u i at hvcut
  push Not at hvcut
  obtain ⟨i,hi⟩ := hvcut
  obtain ⟨y,hy,hR⟩ := walk_ray i hi R
  exact ⟨y,hv.trans (hy.mono (compl_subset_compl.mpr (polygonDomain_subset n u))),hR⟩

theorem finite_polygonDomain {n : ℕ} (hn : 2 ≤ n) {B : ℝ} {u : Dir n → ℝ}
    (hB : ∀ i, u i ≤ B) : (polygonDomain n u).Finite := by
  apply (finite_closedDisk (B/shrink n)).subset
  intro z hz
  obtain ⟨i,hi⟩ := exists_project_ge (n := n) (by omega) (equilateral z)
  have hs : 0 < shrink n := lt_of_lt_of_le (by norm_num) (shrink_ge_half hn)
  have hh := hi.trans (((polygonDomain_subset n u) hz i).trans (hB i))
  exact (le_div_iff₀ hs).2 (by rwa [mul_comm])

theorem polygonDomain_domain {n : ℕ} (hn : 2 ≤ n) {B : ℝ} {u : Dir n → ℝ}
    (hB : ∀ i, u i ≤ B) (hu : ∀ i, 0 ≤ u i) : Arm.Domain (polygonDomain n u) :=
  ⟨finite_polygonDomain hn hB,zero_mem_polygonDomain hu,fun _ => walk_polygonDomain,
    fun _ => polygonDomain_escape hu⟩

theorem polygonHit_subset_boundaryArm {n : ℕ} {u : Dir n → ℝ} (hu : ∀ i, 0 ≤ u i) :
    polygonHit n u ⊆ {ω | Arm.BoundaryArm (polygonDomain n u) ω} := by
  intro ω h
  obtain ⟨i,s,hs,h⟩ := mem_iUnion.mp h
  have hnot : s ∉ polygonDomain n u := fun hm =>
    h.not_ge ((polygonDomain_subset n u) hm i)
  have hcluster : s ∈ originCluster ω := by
    rcases hs with hz | hs
    · subst s
      rw [equilateral_zero,project_zero] at h
      exact False.elim (h.not_ge (hu i))
    · exact hs
  exact Arm.boundary_of_exit (zero_mem_polygonDomain hu) hcluster hnot

theorem boundaryArm_enlarged_subset_polygonHit (n : ℕ) (u : Dir n → ℝ) :
    {ω | Arm.BoundaryArm (polygonDomain n (fun i => u i+2)) ω} ⊆ polygonHit n u := by
  intro ω h
  obtain ⟨s,hs,hpath,z,hz,adj⟩ := h
  have hz' : z ∉ centerCuts n (fun i => u i+2) := by
    intro hcut
    exact hz ((show Walk (centerCuts n (fun i => u i+2)) 0 s from hs).tail adj hcut)
  change ¬∀ i, project (angle n i) (equilateral z) ≤ u i+2 at hz'
  push Not at hz'
  obtain ⟨i,hi⟩ := hz'
  have hend : s ∈ centeredCluster ω := Or.inr
    (mem_originCluster_iff_walk.mpr (hpath.mono inter_subset_left))
  have hd : ‖equilateral z-equilateral s‖ ≤ 1 := by
    obtain ⟨d,hz | hs⟩ := adjacent_has_unit_orientation adj
    · rw [hz,equilateral_add,add_sub_cancel_left]
      exact (euclideanRadius_unit d).le
    · have he : equilateral z-equilateral s = -equilateral (unitStep d) := by
        rw [hs,equilateral_add]
        abel
      rw [he,norm_neg]
      exact (euclideanRadius_unit d).le
  exact mem_iUnion.mpr ⟨i,s,hend,by linarith [projectsClose i (equilateral z) (equilateral s)]⟩

end
end KiwiLean.R398
