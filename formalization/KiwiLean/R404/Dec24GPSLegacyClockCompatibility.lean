import KiwiLean.R404.Dec24GPSCofinalSourcePackage
import KiwiLean.R404.TriangularClockPower

/-! API smoke check: the complete new ordinary-source spatial theorem
and the legacy four-arm clock consumer must load together in one Lean
environment, using the same definitions rather than duplicate constants. -/

#check @KiwiLean.R404.Triangular.Clock.four_prob_le_origin
#check @KiwiLean.R404.Triangular.Clock.Window.multipoint
#check @KiwiLean.R404.Triangular.Clock.four_from_comparisons
#check @KiwiLean.R404.Triangular.GPSPlane.cofinal_spatial_of_published_plane
#print axioms KiwiLean.R404.Triangular.Clock.four_from_comparisons
#print axioms KiwiLean.R404.Triangular.GPSPlane.cofinal_spatial_of_published_plane
