module

public import KiwiLean.Wave39_8Exact

public section
namespace KiwiLean.Wave39_8

open SimpleGraph

theorem wave39_8_ranked_closure : extremalNumber 70 (cycleGraph 4) = 301 := by
  exact ex_70_C4

#print axioms wave39_8_ranked_closure

end KiwiLean.Wave39_8
