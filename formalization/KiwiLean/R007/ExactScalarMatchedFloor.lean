import KiwiLean.R007.ExactCompactPriceFloor
/-! A single witness after exchanging compact record and mesh precision. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open Filter Real
theorem matched_positive_floor {X:ℕ→ℝ}{Y:ℕ→ℕ→ℝ}
    (p:∃c:ℝ,0<c ∧ ∀G:ℕ,0<G→∀ᶠ k in atTop,c≤Y G k)
    (u:∀{c:ℝ},0<c→∃G:ℕ,0<G ∧ ∀ᶠ k in atTop,Y G k≤X k+c/4):
    ∃v:ℝ,0<v ∧ ∀ᶠ k in atTop,v≤X k:=
  let ⟨c,cp,F⟩:=p
  let ⟨G,gp,E⟩:=u cp
  ⟨c/2,half_pos cp,((F G gp).and E).mono (fun k ⟨f,e⟩=>by linarith only[f,e,cp])⟩
#print axioms matched_positive_floor
end KiwiLean.R007.BlockFourier.MacroBridge

