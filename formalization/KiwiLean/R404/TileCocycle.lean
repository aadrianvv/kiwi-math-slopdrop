import KiwiLean.R404.TileThicken

/-! A closed triangular form pulls back to one with zero
square curl. The primitive for axial edges then recovers diagonal
increments next to any doubled center. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Double
variable {x y z p q : Site} {V : Set Site} {ω : Site → Site → ℂ}

def Closed (V : Set Site) (ω : Site → Site → ℂ) : Prop :=
  ∀ ⦃x y z⦄, x ∈ V → y ∈ V → z ∈ V → Near x y → Near y z → Near x z →
    ω x y + ω y z = ω x z

theorem Closed.zero (ok : Closed V ω) (a : x ∈ V) : ω x x = 0 := by
  simpa only [add_eq_right] using ok a a a (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)

theorem Closed.rev (ok : Closed V ω) (a : x ∈ V) (b : y ∈ V) (e : Near x y) :
    ω x y = -ω y x := by
  exact eq_neg_of_add_eq_zero_left
    ((ok a b a e e.symm (Or.inl rfl)).trans (ok.zero a))

def pick (V : Set Site) (p : Site) : Site :=
  if h : p ∈ cover V then h.choose else 0

theorem picked (a : p ∈ cover V) :
    pick V p ∈ V ∧ Near (pick V p + pick V p) p := by
  rw [pick,dite_eq_left a]
  exact a.choose_spec

theorem pick_even (a : x ∈ V) : pick V (x+x) = x := nodes (picked (even.mpr a)).2

def pull (V : Set Site) (ω : Site → Site → ℂ) (p q : Site) :=
  ω (pick V p) (pick V q)

theorem Closed.pullback (ok : Closed V ω) : Closed (cover V) (pull V ω) := by
  intro x y z hx hy hz xy yz xz
  obtain ⟨a,u⟩ := picked hx
  obtain ⟨b,v⟩ := picked hy
  obtain ⟨c,w⟩ := picked hz
  exact ok a b c (project u v xy) (project v w yz) (project u w xz)

theorem right (x : Site) : Near x (x+east) := by
  simp [near_iff,east]

theorem up (x : Site) : Near x (x+north) := by
  simp [near_iff,north]

theorem cross (x : Site) : Near (x+east) (x+north) := by
  simp [near_iff,east,north,abs_le]; omega

theorem Closed.potential (ok : Closed V ω) (dom : Domain V) :
    ∃ P, Potential V (fun x => ω x (x+east)) (fun x => ω x (x+north)) P := by
  apply primitive dom
  rintro x ⟨a,b,c,d⟩
  have e : Near (x+north) (x+east+north) := by rw [add_right_comm]; exact right _
  have f := ok a b c (right _) (cross _) (up _)
  have g := ok b c d (cross _) e (up _)
  rw [curl,add_right_comm x north east]
  linear_combination f - g

end Double

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
