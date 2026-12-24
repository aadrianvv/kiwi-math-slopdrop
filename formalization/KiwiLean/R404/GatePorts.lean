import KiwiLean.R404.GateRim
import KiwiLean.R404.TriangularClockThreads
import KiwiLean.R404.TriangularGridOrient

/-! # Cardinal targets for four alternating arms

Order from the bottom when the first contact is closed and from
the right when it is open. The latter ordering ends one side past
the seam of the rim coordinate.
-/

namespace KiwiLean.R404.Triangular.Nolin.Gates

def port (c : Bool) (i : Fin 4) (r : ℤ) :=
  ((if c then (3:ℤ) else 1) + 2*(i.val:ℤ))*r

def rank (c s t : Bool) : Fin 4 :=
  if c then
    if s then (if t then 3 else 1) else (if t then 2 else 0)
  else
    if s then (if t then 0 else 2) else (if t then 3 else 1)

theorem rank_colour (c s t : Bool) : Clock.parityColor c (rank c s t) = !s := by
  cases c <;> cases s <;> cases t <;> rfl

theorem port_site (c s t : Bool) {r : ℤ} (rp : 0 ≤ r) :
    rimAt r (port c (rank c s t) r) = orientSite s t (r,0) := by
  cases c <;> cases s <;> cases t <;>
    norm_num [rank,port,rimAt,orientSite] <;> split_ifs <;> simp <;> omega

theorem rank_ne (c t t' : Bool) : rank c false t ≠ rank c true t' := by
  intro eq
  have h := rank_colour c false t
  rw [eq,rank_colour] at h
  contradiction

theorem port_range (c : Bool) (i : Fin 4) {r : ℤ} (rp : 0 ≤ r) :
    0 ≤ port c i r ∧ port c i r ≤ 9*r := by
  unfold port
  constructor
  · exact mul_nonneg (by split <;> omega) rp
  · exact mul_le_mul_of_nonneg_right (by split <;> omega) rp

theorem port_gap (c : Bool) {i j : Fin 4} (ij : i < j) {r : ℤ} (rp : 0 ≤ r) :
    port c i r + 2*r ≤ port c j r ∧ port c j r + 2*r ≤ port c i r + 8*r := by
  unfold port
  rw [← add_mul,← add_mul,← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right (by omega) rp,mul_le_mul_of_nonneg_right (by omega) rp⟩

#print axioms port_site
#print axioms port_gap
end KiwiLean.R404.Triangular.Nolin.Gates
