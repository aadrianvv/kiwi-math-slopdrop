import KiwiLean.R011Exposure

namespace KiwiLean.R011

def c (t : ℕ) : ℚ := ((2*t).choose t : ℚ) / 4^t

def H (d : ℕ) : ℚ :=
  if d ≤ 2 then 3/4 else if d ≤ 5 then 5/8 else if d ≤ 7 then 9/16
  else if d = 8 then 17/32 else 33/64

def f (j : ℕ) : ℚ := if j = 6 then 9/16 else exposureDensity j

end KiwiLean.R011
