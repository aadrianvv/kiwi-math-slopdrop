import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.FiniteTwistTable34
import KiwiLean.S0047.FiniteTwistTable43
import KiwiLean.S0047.FiniteTwistTable52

namespace KiwiLean.S0047.FiniteCore.Twist
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive YoungDiagram ColumnLR Contraction Shape
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def catalogue : List Scheme := [table26,
  table27,
  table28,
  table29,
  table30,
  table31,
  table32,
  table33,
  table34,
  table35,
  table37,
  table38,
  table39,
  table40,
  table41,
  table42,
  table43,
  table44,
  table46,
  table47,
  table48,
  table49,
  table50,
  table51,
  table52,
  table53,
  table54,
  table56,
  table58,
  table60,
  table62,
  table64]

theorem all_valid : ∀ s ∈ catalogue, s.Valid := by
  simp only [catalogue,List.forall_mem_cons]
  exact ⟨valid26,
    valid27,
    valid28,
    valid29,
    valid30,
    valid31,
    valid32,
    valid33,
    valid34,
    valid35,
    valid37,
    valid38,
    valid39,
    valid40,
    valid41,
    valid42,
    valid43,
    valid44,
    valid46,
    valid47,
    valid48,
    valid49,
    valid50,
    valid51,
    valid52,
    valid53,
    valid54,
    valid56,
    valid58,
    valid60,
    valid62,
    valid64,by simp⟩

theorem accounted : ∀ i : Fin 55, 16 ≤ i.val → Eligible i → i.val+10 ≠ 61 →
    i ∈ catalogue.map Scheme.index := by decide +kernel

#print axioms accounted
end
end KiwiLean.S0047.FiniteCore.Twist
