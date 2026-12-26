import KiwiLean.R398.KSHexLattice
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Discrete oriented interfaces on the actual triangular-face/honeycomb-edge
mesh. Start and stop are the two neighboring genuine triangle barycentres.
We put red on the right, matching clockwise red outer boundaries. The
raw family of all simple periodic interfaces reverses *samplewise*
under global color exchange. No assertion about a continuum scaling
limit, infinite arms, or laws of different rooms is used. -/
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
open KiwiLean.R398 (flipColors)

abbrev Step := RawEdge

def reverse (e : Step) : Step := (e.1,!e.2)
def first (e : Step) : Tri := triAt e
def last (e : Step) : Tri := triAt (reverse e)
def leftSite (e : Step) : Site :=
  if e.2 then (if e.1.2 = 1 then face₁ e.1 else face₀ e.1)
  else (if e.1.2 = 1 then face₀ e.1 else face₁ e.1)
def rightSite (e : Step) : Site := leftSite (reverse e)
def oriented (w : Config) (e : Step) : Prop := w (leftSite e) = false ∧ w (rightSite e) = true

@[simp] theorem reverse_reverse (e : Step) : reverse (reverse e) = e := by
  rcases e with ⟨m,b⟩
  cases b <;> rfl
@[simp] theorem first_reverse (e : Step) : first (reverse e) = last e := rfl
@[simp] theorem last_reverse (e : Step) : last (reverse e) = first e := by
  simp only [last,reverse_reverse,first]

theorem oriented_flip (w : Config) (e : Step) : oriented (flipColors w) e ↔ oriented w (reverse e) := by
  simp only [oriented,flipColors,rightSite,reverse_reverse,Bool.not_eq_false',Bool.not_eq_true']
  exact and_comm

/-- All indices are genuine steps of the period; no collapsed constant
loops, revisiting a vertex or multi-winding around one cluster. -/
structure IsCycle (p : ℤ) (w : Config) (a : ℤ → Step) : Prop where
  positive : 0 < p
  repeat_step : ∀ i, a (i+p) = a i
  follows : ∀ i, last (a i) = first (a (i+1))
  simple : ∀ i j, i < j → j < i+p → first (a i) ≠ first (a j)
  colour : ∀ i, oriented w (a i)

def back (a : ℤ → Step) (i : ℤ) : Step := reverse (a (-i-1))

@[simp] theorem back_back (a : ℤ → Step) : back (back a) = a := by
  funext i
  simp only [back,reverse_reverse]
  congr 1; omega

theorem IsCycle.flipped {p : ℤ} {w : Config} {a : ℤ → Step} (cycle : IsCycle p w a) :
    IsCycle p (flipColors w) (back a) := by
  have v (i : ℤ) : first (back a i) = first (a (-i)) := by
    change last (a (-i-1)) = first (a (-i))
    have h := cycle.follows (-i-1)
    rw [show -i-1+1 = -i by omega] at h
    exact h
  constructor
  · exact cycle.positive
  · intro i
    apply congrArg reverse
    have H := cycle.repeat_step (-(i+p)-1)
    rw [show -(i+p)-1+p = -i-1 by omega] at H
    exact H.symm
  · intro i
    rw [v]
    change last (reverse (a (-i-1))) = first (a (-(i+1)))
    rw [last_reverse,show -(i+1) = -i-1 by omega]
  · intro i j ij jp eq
    rw [v,v] at eq
    exact cycle.simple (-j) (-i) (by omega) (by omega) eq.symm
  · intro i
    apply (oriented_flip w (back a i)).mpr
    simpa only [back,reverse_reverse] using cycle.colour (-i-1)

theorem cycles_flip_iff (p : ℤ) (w : Config) (a : ℤ → Step) :
    IsCycle p (flipColors w) a ↔ IsCycle p w (back a) := by
  have inv : flipColors (flipColors w) = w := by funext z;simp only [flipColors,Bool.not_not]
  constructor
  · intro H
    simpa only [inv] using H.flipped
  · intro H
    simpa only [back_back] using H.flipped

#print axioms cycles_flip_iff
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface

