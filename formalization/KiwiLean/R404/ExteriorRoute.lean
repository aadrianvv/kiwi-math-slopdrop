import KiwiLean.R404.ExteriorPatch

/-! A finite route for the inward gluing. The tube near the outside
is confined to its own landing patch. Near the origin it stays away
from the opposite central strip. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set
open scoped Classical

def stop (z : Site) (h : ℕ) (s v : Bool) : Site :=
  z + orientSite s v (↑(34*h:ℕ),0)

def innerStrip (z : Site) (h : ℕ) (s : Bool) : Set Site :=
  {x | latticeDist z x ≤ 35*h ∧ (if s then (x-z).1 else (x-z).2).natAbs ≤ h}

structure Inward (n : ℕ) (z : Site) (R m h N : ℕ) (u : Bool → Bool → Site) where
  slot : Bool → Bool → Bool
  nodes : Bool → Bool → Finset Site
  length : ∀ s t, (nodes s t).card ≤ N
  way : ∀ s t, route (nodes s t) h (u s t) (stop z h s (slot s t))
  last : ∀ s t, stop z h s (slot s t) ∈ nodes s t
  room : ∀ s t, tube (nodes s t) h ⊆ axisRectangle 0 0 n n \ {z}
  away : ∀ s t, ∀ a, face n s t a → a ∉ tube (nodes s t) h
  localize : ∀ s t, ∀ x ∈ tube (nodes s t) h, R ≤ latticeDist z x →
    latticeDist (u s t) x + h ≤ 2*m
  protect : ∀ s t, Disjoint (tube (nodes s t) h) (innerStrip z h (!s))
  disjoint : ∀ t t', Disjoint (tube (nodes false t) h) (tube (nodes true t') h)

end KiwiLean.R404.Triangular.Nolin.Gates
