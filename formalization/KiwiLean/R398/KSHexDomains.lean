import KiwiLean.R398.ArmDomain
import KiwiLean.R404.TriangularContourBoxes

/-! No holes for the particular site domains: the stated escape property
implies a single exterior lattice component. This is obtained by explicit
horizontal and vertical walks in the exterior of a large integer square. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular
open scoped BigOperators Classical
noncomputable section

def cornerOf (r : ℕ) : Site := ((r:ℤ)+1,(r:ℤ)+1)

def farCoord (r : ℕ) : Set ℤ := {x | x < -(r:ℤ) ∨ (r:ℤ) < x}

theorem coord₀_far_or_coord₁ {x : Site} {r : ℕ} (h : x ∉ boxAround 0 r) :
    x.1 ∈ farCoord r ∨ x.2 ∈ farCoord r := by
  rw [boxAround_eq_prod] at h
  change ¬ ((0-(r:ℤ) ≤ x.1 ∧ x.1 ≤ 0+r) ∧ (0-(r:ℤ) ≤ x.2 ∧ x.2 ≤ 0+r)) at h
  change (x.1 < -(r:ℤ) ∨ (r:ℤ) < x.1) ∨ x.2 < -(r:ℤ) ∨ (r:ℤ) < x.2
  omega

theorem coord₀_outside {x : Site} {r : ℕ} (h : x.1 ∈ farCoord r) : x ∉ boxAround 0 r := by
  rw [boxAround_eq_prod]
  change x.1 < -(r:ℤ) ∨ (r:ℤ) < x.1 at h
  intro mem
  change (0-(r:ℤ) ≤ x.1 ∧ x.1 ≤ 0+r) ∧ _ at mem
  omega

theorem coord₁_outside {x : Site} {r : ℕ} (h : x.2 ∈ farCoord r) : x ∉ boxAround 0 r := by
  rw [boxAround_eq_prod]
  change x.2 < -(r:ℤ) ∨ (r:ℤ) < x.2 at h
  intro mem
  change _ ∧ (0-(r:ℤ) ≤ x.2 ∧ x.2 ≤ 0+r) at mem
  omega

theorem cornerOf_exterior (r : ℕ) : cornerOf r ∉ boxAround 0 r :=
  coord₀_outside (Or.inr (by simp [cornerOf]))

theorem walk_outer_corner {x : Site} {r : ℕ} (outside : x ∉ boxAround 0 r) :
    Walk (boxAround 0 r)ᶜ x (cornerOf r) := by
  let L : ℤ := (r:ℤ)+1
  have far : L ∈ farCoord r := Or.inr (by dsimp [L]; omega)
  have hor (s t u : ℤ) (hu : u ∈ farCoord r) :
      Walk (boxAround 0 r)ᶜ (s,u) (t,u) :=
    (walk_integer_row (l := min s t) (u := max s t) hu
      ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩).mono
        (fun _ q => coord₁_outside q.2)
  have ver (s t u : ℤ) (hu : u ∈ farCoord r) :
      Walk (boxAround 0 r)ᶜ (u,s) (u,t) :=
    (walk_integer_column (l := min s t) (u := max s t) hu
      ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩).mono
        (fun _ q => coord₀_outside q.1)
  rcases coord₀_far_or_coord₁ outside with h|h
  · exact (ver x.2 L x.1 h).trans (hor x.1 L L far)
  · exact (hor x.1 L x.2 h).trans (ver x.2 L L far)

theorem euclideanRadius_le_box {x : Site} {r : ℕ} (hx : x ∈ boxAround 0 r) :
    euclideanRadius x ≤ 2*r := by
  rw [boxAround_eq_prod] at hx
  change ((0-(r:ℤ) ≤ x.1 ∧ x.1 ≤ 0+(r:ℤ)) ∧ (0-(r:ℤ) ≤ x.2 ∧ x.2 ≤ 0+(r:ℤ))) at hx
  simp only [zero_sub,zero_add] at hx
  have a : |(x.1:ℝ)| ≤ r := by exact_mod_cast (abs_le.mpr hx.1)
  have b : |(x.2:ℝ)| ≤ r := by exact_mod_cast (abs_le.mpr hx.2)
  have pos : 0 ≤ (r:ℝ) := Nat.cast_nonneg _
  have prod_bound : (x.1:ℝ)*(x.2:ℝ) ≤ (r:ℝ)^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,pow_two]
    exact mul_le_mul a b (abs_nonneg _) pos
  have sa := (sq_le_sq₀ (abs_nonneg (x.1:ℝ)) pos).mpr a
  have sb := (sq_le_sq₀ (abs_nonneg (x.2:ℝ)) pos).mpr b
  rw [sq_abs] at sa sb
  have hn := euclideanRadius_sq x
  apply (sq_le_sq₀ (show 0 ≤ euclideanRadius x from norm_nonneg _) (by positivity)).mp
  change euclideanRadius x ^ 2 ≤ _
  nlinarith [sq_nonneg (r:ℝ)]

theorem finite_inside_box {V : Set Site} (h : V.Finite) : ∃ r : ℕ, V⊆boxAround 0 r := by
  let r := ∑ x ∈ h.toFinset, siteRadius x
  refine ⟨r,fun x hx => ?_⟩
  change latticeDist 0 x ≤ r
  simp only [latticeDist,sub_zero]
  exact Finset.single_le_sum (f := siteRadius) (fun _ _ => Nat.zero_le _) (h.mem_toFinset.mpr hx)

theorem exterior_root {V : Set Site} (dom : Domain V) :
    ∃ r : Site, r∉V ∧ ∀ x∉V, Walk Vᶜ x r := by
  obtain ⟨n,hs⟩ := finite_inside_box dom.1
  refine ⟨cornerOf n,fun h => cornerOf_exterior n (hs h),fun x hx => ?_⟩
  obtain ⟨y,path,large⟩ := dom.2.2.2 x hx (2*n)
  have out : y∉boxAround 0 n := fun mem => (not_lt_of_ge (euclideanRadius_le_box mem)) large
  exact path.trans ((walk_outer_corner out).mono (compl_subset_compl.mpr hs))

theorem walk_all (x y : Site) : Walk Set.univ x y := by
  obtain ⟨r,sub⟩ := finite_inside_box (show ({x,y} : Set Site).Finite from
    (Set.finite_singleton y).insert x)
  exact (walk_boxAround (sub (Or.inl rfl)) (sub (Or.inr rfl))).mono (Set.subset_univ _)

#print axioms walk_outer_corner
#print axioms exterior_root
#print axioms walk_all

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
