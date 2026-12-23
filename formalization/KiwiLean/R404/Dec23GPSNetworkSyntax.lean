import KiwiLean.R404.TriangularPaths

noncomputable section
open Real Set Function Relation
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork

def paths (V A B : Set Site) : Prop := ∃a∈A, ∃b∈B,Walk V a b

structure Net (v : Type*) where
  direct : Bool
  start : v→Bool
  stop : v→Bool
  edge : v→v→Bool

def Net.accepts {v : Type*} (N : Net v) (enabled : v→Bool) : Prop := N.direct=true ∨
  ∃i j : v,enabled i=true ∧ N.start i=true ∧ ReflTransGen (fun h k => N.edge h k=true ∧ enabled k=true) i j ∧ N.stop j=true

end KiwiLean.R404.Triangular.GPSNetwork
