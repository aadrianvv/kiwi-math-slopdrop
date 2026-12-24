import KiwiLean.R412.SearchDimensionSchema
import KiwiLean.R412.ScaleTable
import KiwiLean.R412.JointGrid
import KiwiLean.R412.ClockKernelCost

/-! A polynomial in the actual source vertex count bounds the complete
finite trial tape (LP restarts, dyadic scales, private clock samples,
paint/shift draws, and the final finite perturbation). The proof uses
a bound on the number of bits in a grid coordinate, never its enormous
denominator as a constant. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Routing.Diagram.Search.Schema
open Adaptive Bump.Exact Perturbation.Exact Spread

structure CoinShape (h : ℕ) where
  n : ℕ
  z : ℕ
  e : ℕ
  m : ℕ
  vertices : z ≤ n+4*h
  edges : e ≤ 3*h
  columns : m ≤ cols (4*h+1) n

namespace CoinShape
variable {h : ℕ} (a : CoinShape h)
def depth := ScaleTable.depth a.z (directions h)
def gen := ScaleTable.last a.z (directions h)
def shifts := Perturbation.levels a.z
def grid := Nat.clog 2 (4*a.z^2)
def coins := supplyBits a.z a.e (4096*a.depth) a.gen a.m a.shifts a.grid
  (RandomClock.attempts a.z (4096*a.depth) a.gen a.m) (2*(a.shifts+4))

theorem source_polynomial (h : ℕ) : Growth (@CoinShape.n h) coins := by
  let n := @CoinShape.n h
  have V : Growth n CoinShape.z := ((Growth.self n).add (Growth.const (4*h))).mono CoinShape.vertices
  have E : Growth n CoinShape.e := (Growth.const (3*h)).mono CoinShape.edges
  have P : Growth n CoinShape.m := ((dimensions_polynomial (4*h+1)).1.pull n).mono CoinShape.columns
  have L : Growth n shifts := ((Growth.const 2).mul V).clog (fun _ => 2)
  have D : Growth n depth := (Growth.const ((directions h+1)^2)).mul L
  have N : Growth n gen := (V.pow 2).clog (fun c => ScaleTable.base c.z (directions h))
  have W : Growth n grid := ((Growth.const 4).mul (V.pow 2)).clog (fun _ => 2)
  have F := (Growth.const 4096).mul D
  exact Growth.supply V E F N P L W (Growth.trials V F N P) ((Growth.const 2).mul (L.add (Growth.const 4)))
end CoinShape
#print axioms CoinShape.source_polynomial
end KiwiLean.R412.Routing.Diagram.Search.Schema
