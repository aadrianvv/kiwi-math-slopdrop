import KiwiLean.S0047.FiniteTenPairing

/-! Literal integer inputs for the thirteen small ordinary Specht certificates. -/
namespace KiwiLean.S0047.BalancedTiny
noncomputable section
def size (a b c d:ℕ) := a+2*b+3*c+4*d
def val (a b c d i:ℕ) := (if i<1 then a else 0)+(if i<2 then b else 0)+(if i<3 then c else 0)+(if i<4 then d else 0)
def height (a b c d:ℕ) := if 0<d then 4 else if 0<c then 3 else if 0<b then 2 else if 0<a then 1 else 0
def rows (a b c d:ℕ) := (List.range (height a b c d)).map (val a b c d)
def check (a b c d:ℕ) : Bool :=
  let n:=size a b c d
  let src:=rows (n%2) (n/2) 0 0
  let target:=rows a b c d
  decide (0<quickRowNumerator n tenChar src target true+quickRowNumerator n tenChar src target false)


end
end KiwiLean.S0047.BalancedTiny
