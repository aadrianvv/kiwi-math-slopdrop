import KiwiLean.R398.KSHexStroke
import KiwiLean.R398.KSHexFaces
import KiwiLean.R398.PeelConvex

/-!
# Centers meeting a honeycomb vertex

The sum of three squared distances differs from three times the
squared distance to the barycenter by a constant. On the lattice
its minimum is attained exactly at the three incident centers.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

def corner (t : Tri) := if t.2 then t.1+east+north else t.1

theorem hub_bary (t : Tri) :
    hub t = (center (corner t) + center (t.1+east) + center (t.1+north))/3 := by
  obtain ⟨p,h⟩ := t
  have a : center east = 1 := SC.Grid.east_center
  have b : center north = sixty := SC.Grid.north_center
  cases h <;> simp only [hub,corner,Bool.false_eq_true,ite_false,ite_true,
    SC.Grid.center_add,a,b] <;> ring

def energy (t : Tri) (x : Site) :=
  dist (center (corner t)) (center x)^2 +
    dist (center (t.1+east)) (center x)^2 + dist (center (t.1+north)) (center x)^2

theorem energy_diff (t : Tri) (x y : Site) :
    energy t x - energy t y =
      3 * (dist (hub t) (center x)^2 - dist (hub t) (center y)^2) := by
  simp only [hub_bary,energy,dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.add_re,Complex.add_im]
  ring

variable {t : Tri} {x : Site}

theorem energy_min (h : around t x) : energy t x = 2 := by
  have a : adjacent (corner t) (t.1+east) := by
    obtain ⟨p,b⟩ := t
    cases b <;> simp [corner,east,north,adjacent]
  have b : adjacent (corner t) (t.1+north) := by
    obtain ⟨p,b⟩ := t
    cases b <;> simp [corner,east,north,adjacent]
  have c : adjacent (t.1+east) (t.1+north) := by simp [adjacent,east,north];omega
  change x = corner t ∨ _ at h
  rcases h with rfl|rfl|rfl <;>
    norm_num [energy,unit_distance a,unit_distance b,unit_distance c,
      unit_distance (adjacent_symm a),unit_distance (adjacent_symm b),
      unit_distance (adjacent_symm c)]

theorem energy_gap (h : ¬ around t x) : 3 ≤ energy t x := by
  change ¬ (x = corner t ∨ x = t.1+east ∨ x = t.1+north) at h
  push Not at h
  unfold energy
  linarith only [one_le_pow₀ (separated h.1.symm) (n := 2),
    one_le_pow₀ (separated h.2.1.symm) (n := 2),one_le_pow₀ (separated h.2.2.symm) (n := 2)]

theorem hub_tile : hub t ∈ tile x ↔ around t x := by
  constructor
  · intro inside
    by_contra off
    have low : energy t (corner t) = 2 := energy_min (Or.inl rfl)
    have cmp := pow_le_pow_left₀ dist_nonneg (inside (corner t)) 2
    linarith only [low,energy_gap off,energy_diff t x (corner t),cmp]
  intro hx y
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  have low : 2 ≤ energy t y := by
    by_cases h : around t y
    · exact (energy_min h).ge
    linarith only [energy_gap h]
  linarith only [energy_min hx,energy_diff t x y,low]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
