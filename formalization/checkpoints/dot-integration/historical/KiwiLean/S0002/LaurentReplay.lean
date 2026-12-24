import KiwiLean.S0002.LaurentGrid

/-! Executable cross-check of the original JavaScript certificate. This is
not a kernel theorem for the grid: `#eval` runs the compiler. The arithmetic
uses exact integers. The finite geodesic bridge is a separate obligation. -/
namespace KiwiLean.S0002.LaurentGrid

def failures : List (Nat × Nat) := Id.run do
  let mut bad := []
  for i in [:73] do
    for j in [:i+1] do
      if !gridPass i j then bad := (i,j)::bad
  return bad

#eval failures
end KiwiLean.S0002.LaurentGrid
