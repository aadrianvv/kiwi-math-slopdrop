import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Basic
/-! # Exact Klein polynomials for the three sporadic spherical passports
The icosahedral identity is Klein's classical degree-60 invariant relation.
See, e.g., Crass, *Completely Solving the Quintic by Iteration*,
https://doi.org/10.1007/s44007-022-00027-w (our variable differs by a sign).
We verify the coefficient identities and a Bézout identity natively.
No claim of a new formula is made. -/
namespace KiwiLean.R405
noncomputable section
namespace PlatonicRead
variable {R:Type*} [CommRing R]
def tetA (t:R):R:=t^2+6*t-3
def tetB (t:R):R:=t^2-6*t-3
def octA (t:R):R:=t^2+14*t+1
def octB (t:R):R:=t^3-33*t^2-33*t+1
def icoF (t:R):R:=t^2+11*t-1
def icoH (t:R):R:=t^4-228*t^3+494*t^2+228*t+1
def icoT (t:R):R:=t^6+522*t^5-10005*t^4-10005*t^2-522*t+1
theorem tetra_identity (z:R):tetA (z^2)^3-(6*z*((z^2)^2+3))^2=tetB (z^2)^3:=by
  unfold tetA tetB
  ring
theorem octa_identity (t:R):octA t^3-108*t*(t-1)^4=octB t^2:=by
  unfold octA octB
  ring
theorem icosa_identity (t:R):icoH t^3+1728*t*icoF t^5=icoT t^2:=by
  unfold icoH icoF icoT
  ring
theorem icosa_no_common_certificate (t:R) :
    (11*t+122)*icoH t+(-11*t^3+2507*t^2-5206*t-3003)*icoF t=3125 :=by
  unfold icoH icoF
  ring
theorem icosa_nocommon (t:ℂ) : icoH t≠0 ∨ icoF t≠0 :=by
  by_contra! h
  have E:=icosa_no_common_certificate t
  rw [h.1,h.2] at E
  norm_num at E
#print axioms tetra_identity
#print axioms octa_identity
#print axioms icosa_identity
#print axioms icosa_nocommon
end PlatonicRead
end
end KiwiLean.R405