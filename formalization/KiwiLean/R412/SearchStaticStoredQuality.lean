import KiwiLean.R412.SearchStaticRawShape
import KiwiLean.R412.SearchStaticWordBudgets
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch ForestMeter SparseMeter BitWork Spread
variable {h k n:ℕ} {V E:Type}
theorem PriceCase.storedQuality (a:PriceCase h k) :
    a.charge.1.length=a.visits.seq.1.length ∧
    ∀t∈a.charge.1,t.cells.length=a.w.numCols ∧ t.Fits (1+8*a.wireBound) ∧ positiveLine t := by
  have pos:0<a.m:=(show 0<a.n by have X:=a.two;omega).trans_le a.sizes.1
  have scales (j:ℕ) : 0<value (scaleRead a.scales.1 j).1 := by
    have H:=scaleRead_val (directions h) a.m j
    have P:0<(ScaleTable.base a.m (directions h):ℚ):=by exact_mod_cast (Nat.zero_lt_of_lt (ScaleTable.base_pos _ pos))
    have Z:0<(value (scaleRead a.scales.1 j).1:ℚ):=by rw [H];exact pow_pos P _
    exact_mod_cast Z
  have R:=raw_shape a.p (a.col.address a.w a.d) a.denSeeds.1.K a.denSeeds.1.den a.denSeeds.1.len (scaleRead a.scales.1) a.visits.seq.1 scales
  have words:a.charge.1=a.emittedTable.1:=matrixFirst a.rows a.o a.z a.w a.t a.base a.colour a.d a.caps a.hits
  rw [words,a.emittedContents]
  exact ⟨R.1,fun t h=>⟨(R.2 t h).1,(a.wire_priced.2 t h).2,(R.2 t h).2⟩⟩
#print axioms PriceCase.storedQuality
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
