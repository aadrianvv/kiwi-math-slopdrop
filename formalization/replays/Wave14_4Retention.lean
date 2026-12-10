import KiwiLean.Wave14_4

open KiwiLean.Wave14_4

/-- Execute the exact Bool premises of the certificate theorems using the compiled
facet recurrence. This program is the external part of the dimension 3 and 4 proof. -/
def main : IO Unit := do
  for (d,n,fs) in [(3,5,retained3), (4,6,retained4)] do
    unless retainedTest fs d n do
      throw (IO.userError s!"retained facet premise failed at ({d},{n})")
    IO.println s!"({d},{n}): all {fs.length} listed facets occur at both adjacent indices"
