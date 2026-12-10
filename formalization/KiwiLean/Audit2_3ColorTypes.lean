module
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace KiwiLean.Audit2_3

def UniformSupports (n k l : ℕ) := {s : Finset (ZMod n) //
  s.card = l ∧ (k : ZMod n) * (∑ a ∈ s, a) = 1}

def Ordered42 (n : ℕ) := {p : ZMod n × ZMod n //
  p.1 ≠ p.2 ∧ 4*p.1 + 2*p.2 = 1}

end KiwiLean.Audit2_3
