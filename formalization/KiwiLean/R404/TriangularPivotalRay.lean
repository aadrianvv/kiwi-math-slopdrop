import KiwiLean.R404.TriangularEuclideanDisk
import KiwiLean.R404.TriangularContourBoxes

/-! # A supporting ray for the circular Russo cutoff

A lattice cycle with bounded inside cannot enclose a site above a
strict supporting line of all of its vertices. A ray using a
projection-maximizing lattice step provides the discrete escape.
This deals with the exact Euclidean first-exit shell, not a square
replacement. -/

namespace KiwiLean.R404.Triangular

open Set Real
open scoped InnerProductSpace
noncomputable section

def signedUnit (i : Fin 6) : Site := ![(1,0),(0,1),(1,-1),(-1,0),(0,-1),(-1,1)] i

theorem signedUnit_adjacent (x : Site) (i : Fin 6) : adjacent x (x+signedUnit i) := by
  fin_cases i <;> norm_num [adjacent,signedUnit,add_sub_assoc] <;> omega

theorem adjacent_signedUnit {x y : Site} (e : adjacent x y) :
    ∃ i : Fin 6, y=x+signedUnit i := by
  obtain ⟨d,h|h⟩ := adjacent_has_unit_orientation e
  · cases d
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  have inv : y=x-unitStep d := eq_sub_of_add_eq h.symm
  cases d
  · exact ⟨3,inv.trans (by change x-unitStep .east=x+(-unitStep .east); exact sub_eq_add_neg _ _)⟩
  · exact ⟨4,inv.trans (by change x-unitStep .north=x+(-unitStep .north); exact sub_eq_add_neg _ _)⟩
  · exact ⟨5,inv.trans (by change x-unitStep .southeast=x+(-unitStep .southeast); exact sub_eq_add_neg _ _)⟩

def euclideanProjection (v : EuclideanSpace ℝ (Fin 2)) : Site →+ ℝ where
  toFun x := ⟪v,equilateral x⟫_ℝ
  map_zero' := by
    rw [show equilateral 0=0 from norm_eq_zero.mp euclideanRadius_zero,inner_zero_right]
  map_add' x y := by rw [equilateral_add,inner_add_right]

theorem exists_projection_step (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ i : Fin 6, 0≤euclideanProjection v (signedUnit i) ∧
      ∀ j : Fin 6, euclideanProjection v (signedUnit j) ≤ euclideanProjection v (signedUnit i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6))
    (fun j => euclideanProjection v (signedUnit j)) Finset.univ_nonempty
  refine ⟨i,?_,fun j => hi j (Finset.mem_univ _)⟩
  have h₀ := hi 0 (Finset.mem_univ _)
  have h₃ := hi 3 (Finset.mem_univ _)
  have he : signedUnit 3 = -signedUnit 0 := rfl
  change euclideanProjection v (signedUnit 3)≤euclideanProjection v (signedUnit i) at h₃
  rw [he,map_neg] at h₃
  linarith only [h₀,h₃]

theorem signedUnit_ray_injective (x : Site) (i : Fin 6) :
    Function.Injective (fun n : ℕ => x+n • signedUnit i) := by
  intro m n e
  have f := congrArg Prod.fst e
  have g := congrArg Prod.snd e
  fin_cases i <;> norm_num [signedUnit,nsmul_eq_mul] at f g <;> omega

theorem signedUnit_ray_succ (x : Site) (i : Fin 6) (n : ℕ) :
    x+(n+1) • signedUnit i=(x+n • signedUnit i)+signedUnit i := by
  rw [add_nsmul,one_nsmul,add_assoc]

namespace LatticeCycle

theorem inside_projection_lt {C : LatticeCycle} {c : Site} (hC : C.Surrounds c)
    {v : EuclideanSpace ℝ (Fin 2)} {b : ℝ} (line : ∀ q ∈ C.vertices, euclideanProjection v q < b)
    {x : Site} (hx : x∈C.inside c) : euclideanProjection v x < b := by
  by_contra! h
  obtain ⟨i,nonneg,_⟩ := exists_projection_step v
  let ray := fun n : ℕ => x+n • signedUnit i
  have off (n : ℕ) : ray n∈C.verticesᶜ := by
    intro hit
    have low : b ≤ euclideanProjection v (ray n) := by
      change b ≤ euclideanProjection v (x+n • signedUnit i)
      rw [map_add,map_nsmul,nsmul_eq_mul]
      exact h.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) nonneg))
    exact (not_lt_of_ge low) (line _ hit)
  have w (n : ℕ) : Walk C.verticesᶜ x (ray n) := by
    induction n with
    | zero =>
      have e : ray 0=x := by simp [ray]
      rw [e]
      exact Walk.refl (e ▸ off 0)
    | succ n ih =>
      have e : ray (n+1)=ray n+signedUnit i := signedUnit_ray_succ x i n
      exact ih.tail (e.symm ▸ signedUnit_adjacent (ray n) i) (off (n+1))
  obtain ⟨R,bound⟩ := hC.2
  have sub : Set.range ray ⊆ boxAround c R := by
    rintro z ⟨n,rfl⟩
    apply bound
    exact C.inside_of_walk_disjoint_vertices hx (w n) (Set.disjoint_left.mpr fun _ e q => e q)
  exact (Set.infinite_range_of_injective (signedUnit_ray_injective x i))
    ((finite_boxAround _ _).subset sub)

theorem circular_exit_outside {C : LatticeCycle} {c y : Site} {A : Set Site} {r : ℝ}
    (hC : C.Surrounds c) (hr : 0<r) (hy : r≤euclideanRadius y)
    (bounds : ∀ x∈A, euclideanRadius x<r)
    (neigh : ∀ q∈C.vertices, ∃ a∈A, adjacent a q) :
    y∉C.inside c := by
  intro inside
  let v := equilateral y
  let f := euclideanProjection v
  obtain ⟨i,_,maxStep⟩ := exists_projection_step v
  let z := y+signedUnit i
  have line (q : Site) (hq : q∈C.vertices) : f q < f z := by
    obtain ⟨a,ha,adj⟩ := neigh q hq
    obtain ⟨j,eq⟩ := adjacent_signedUnit adj
    have hn : 0<‖v‖ := hr.trans_le hy
    have lt : ‖equilateral a‖<‖v‖ := (bounds a ha).trans_le hy
    have proj : f a < f y := by
      change ⟪v,equilateral a⟫_ℝ < ⟪v,v⟫_ℝ
      rw [real_inner_self_eq_norm_sq,pow_two]
      exact (real_inner_le_norm _ _).trans_lt (mul_lt_mul_of_pos_left lt hn)
    rw [eq,map_add,show f z=f y + f (signedUnit i) from map_add f _ _]
    exact add_lt_add_of_lt_of_le proj (maxStep j)
  have off : z∉C.inside c := fun h =>
    (lt_irrefl _) (inside_projection_lt hC line h)
  exact (lt_irrefl _) (line z (C.adjacent_leave_inside inside (signedUnit_adjacent y i) off))

end LatticeCycle

#print axioms LatticeCycle.inside_projection_lt
#print axioms LatticeCycle.circular_exit_outside

end
end KiwiLean.R404.Triangular

