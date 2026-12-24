import KiwiLean.R404.TriangularClockThreads
import KiwiLean.R404.TriangularReservoirAtoms
import KiwiLean.R404.Dec23BoardArmMenger

/-! # Triangular lattice rings with six half-open sides -/
namespace KiwiLean.R404.Triangular.Switch

def hexRad (x : Site) : ℕ := max (max x.1.natAbs x.2.natAbs) (x.1+x.2).natAbs

namespace Wire

def side (i : Fin 6) (r t : ℕ) : Site :=
  let n := (r : ℤ)
  let a := (t : ℤ)
  ![(n-a,a),(-a,n),(-n,n-a),(a-n,-a),(a,-n),(n,a-n)] i

variable {r t s : ℕ} {i j : Fin 6}

theorem side_rad (i : Fin 6) (h : t ≤ r) : hexRad (side i r t) = r := by
  fin_cases i <;> simp [side,hexRad] <;> omega

theorem side_exists {q : Site} (h : hexRad q = r) (hr : 0 < r) :
    ∃ (i : Fin 6) (t : ℕ), t < r ∧ side i r t = q := by
  obtain ⟨a,b⟩ := q
  simp only [hexRad] at h
  by_cases h0 : a+b = r ∧ 0 < a
  · exact ⟨0,b.natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩
  by_cases h1 : b = r ∧ -(r:ℤ) < a
  · exact ⟨1,a.natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩
  by_cases h2 : a = -(r:ℤ) ∧ 0 < b
  · exact ⟨2,(a+b).natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩
  by_cases h3 : a+b = -(r:ℤ) ∧ a < 0
  · exact ⟨3,b.natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩
  by_cases h4 : b = -(r:ℤ) ∧ a < r
  · exact ⟨4,a.natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩
  exact ⟨5,(a+b).natAbs,by omega,by simp [side,abs_eq_max_neg]; omega⟩

set_option maxHeartbeats 800000 in
theorem side_inj (ht : t < r) (hs : s < r) (e : side i r t = side j r s) :
    i = j ∧ t = s := by
  fin_cases i <;> fin_cases j <;> simp [side] at e ⊢ <;> omega

theorem side_step (i : Fin 6) (r t : ℕ) :
    adjacent (side i r t) (side i r (t+1)) := by
  fin_cases i <;> norm_num [adjacent,side]
  omega

theorem side_in (i : Fin 6) (r t s : ℕ) (h : t = s ∨ t = s+1) :
    adjacent (side i (r+1) t) (side i r s) := by
  rcases h with rfl|rfl <;> fin_cases i <;> norm_num [adjacent,side] <;> omega

theorem side_next (i : Fin 6) (r : ℕ) : side i r r = side (i+1) r 0 := by
  fin_cases i <;> simp [side]

theorem corner (i : Fin 6) : side i 1 0 = Clock.neighbor i := by
  fin_cases i <;> rfl
end Wire
end KiwiLean.R404.Triangular.Switch
