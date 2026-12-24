import KiwiLean.R412.SearchStaticAxisDegree
set_option autoImplicit false
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Spread
def distanceCash (h i D:ℕ) :=
  let y:=unaryMul (growth h ^ i) D;let z:=unaryMul (10^6*h^2) y.1
  (z.1,y.2+z.2+4)
def rangeCash (h:ℕ) (d:ℕ×ℕ) :=
  let v:=unaryMul (100*extent h) d.1
  (v.1,v.2+d.2+4)
theorem distanceCash_val (h i D:ℕ) : (distanceCash h i D).1=distanceUnit h i D := by
  simp only [distanceCash,(unaryMul_val ..).1,distanceUnit]
theorem rangeCash_val (h i D:ℕ) : (rangeCash h (distanceCash h i D)).1=100*extent h*distanceUnit h i D := by
  simp only [rangeCash,(unaryMul_val ..).1,distanceCash_val]
#print axioms distanceCash_val
#print axioms rangeCash_val
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
