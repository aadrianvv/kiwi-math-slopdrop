import KiwiLean.R404.Dec23AreaPointChart

/-! The fixed Euclidean-to-axial homeomorphism of the area observations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
def planarAxial : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  Complex.equivRealProdCLM.symm.toHomeomorph.trans areaAxialChart

end KiwiLean.R404.Triangular.RecordCross
end
