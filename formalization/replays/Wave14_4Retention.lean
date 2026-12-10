import KiwiLean.Wave14_4

open KiwiLean.Wave14_4

/-- Cross-check the kernel-proved retention theorems by constructing the two
full facet families in each base dimension. -/
def main : IO Unit := do
  for (d,n,fs) in [(3,5,retained3), (4,6,retained4)] do
    unless retainedTest fs d n do
      throw (IO.userError s!"retained facet premise failed at ({d},{n})")
    IO.println s!"({d},{n}): all {fs.length} listed facets occur at both adjacent indices"
