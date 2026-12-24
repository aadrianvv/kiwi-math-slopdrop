import KiwiLean.R412.CatalogueMenu

/-! # R412: the arithmetic threshold is exactly the advertised one -/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
namespace KiwiLean.R412.Routing.Scheme
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]

omit [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [Fintype L] in
theorem ampScale_eq (R : Scheme X J I B L E) : (ampScale R.Δ R.M:ℝ) = R.T₀ := by
  change _ = 10*(1000000*(R.Δ:ℝ))*R.M
  simp [ampScale]

omit [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L] [Fintype L] in
theorem density_eq (R : Scheme X J I B L E) :
    (Perturbation.Exact.density R.M R.N (Fintype.card E) R.b R.Δ:ℝ) = R.densityFactor := by
  simp only [Perturbation.Exact.density,densityFactor,Charts.Group,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin,Parameters.lam,Parameters.alpha,Rat.cast_add,
    Rat.cast_max,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat,
    scalePrice_eq,bumpPrice_eq]

namespace Catalogue
variable [Fintype B] [DecidableEq B] [DecidableEq E] [DecidableEq X] (C : R.Catalogue)
    {raw : E → X → ℚ} {u : X → Bool} (hu : ∀ x, u x = true ↔ R.aux x)

include hu in
theorem ceiling_eq :
    ((C.menu raw u).ceilingQ R.tables R.M (levels (Fintype.card X)):ℝ) =
      R.threshold (Fintype.card C.Test) := by
  rw [Menu.ceilingQ,C.extra_eq hu,limit_eq]
  change 4 * Tuples.budget (R.M * separationFactor ((R.b:ℚ):ℝ) (ampScale R.Δ R.M))
    ((Perturbation.Exact.density R.M R.N (Fintype.card E) R.b R.Δ:ℝ)*((R.budget:ℚ):ℝ))
    (levels (Fintype.card X)) (Fintype.card C.Test) (Fintype.card X) R.auxiliary.card = _
  rw [density_eq,ampScale_eq,Rat.cast_natCast,Rat.cast_natCast]
  rfl

#print axioms density_eq
#print axioms ceiling_eq
end Catalogue
end KiwiLean.R412.Routing.Scheme
