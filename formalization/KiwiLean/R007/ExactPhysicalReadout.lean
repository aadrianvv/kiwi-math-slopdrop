import KiwiLean.R007.PhysicalQuadraturePacket
/-! Bind the actual cell integrand evaluated by the ambient isonormal
map to the common all-k packet envelope; no equality of chosen Lp
representatives is assumed off the common full-measure event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open ProbabilityTheory MeasureTheory Filter Set Finset Real KiwiLean.P4a.Isonormal KiwiLean.R033
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem actual_cell_readout {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (J : Lp ℝ 2 (volume:Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P) (k i : ℕ) (hi : 0 < i) :
    ∀ᵐz ∂P, min 1 ((k:ℝ)/i)*J (unitCellLoad i) z - J (trueCappedCell k i hi) z =
      quCoeff i k * J (quLoad i hi) z := by
  let c := min 1 ((k:ℝ)/i)
  let a := quCoeff i k
  rw [trueCappedCell,map_sub,map_smul,map_smul]
  filter_upwards [Lp.coeFn_sub (c • J (unitCellLoad i)) (a • J (quLoad i hi)),
    Lp.coeFn_smul c (J (unitCellLoad i)),Lp.coeFn_smul a (J (quLoad i hi))] with z h h₁ h₂
  change c*J (unitCellLoad i) z - (c • J (unitCellLoad i)-a • J (quLoad i hi)) z =
    a*J (quLoad i hi) z
  rw [h];change _ - ((c • J (unitCellLoad i)) z-(a • J (quLoad i hi)) z)=_
  rw [h₁,h₂];change _-(c * J (unitCellLoad i) z-a * J (quLoad i hi) z)=_
  ring

theorem actual_capped_quadrature {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (J : Lp ℝ 2 (volume:Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hJ : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (L n : ℕ) (pL : 0 < L) (pn : 0 < n) (nL : n ≤ L) :
    ∃ B : Ω → ℝ, Measurable B ∧
      (∀ᵐz ∂P, ∀ k : ℕ,
        |∑ i:Fin n,(min 1 ((k:ℝ)/(L+i.val:ℕ))*J (unitCellLoad (L+i.val)) z-
          J (trueCappedCell k (L+i.val) (by omega)) z)| ≤ min 1 ((k:ℝ)/L)*B z) ∧
      ∀ p : ℕ, Integrable (fun z=>B z^p) P ∧ (∫z,B z^p ∂P) ≤ 2^p*normalMoment p := by
  let X := fun (i : Fin n) => J (quLoad (L+i.val) (by omega))
  let B := fun z:Ω => (2*(L:ℝ))*(∑i:Fin n,|X i z|)
  obtain ⟨mb,hb,hm⟩ := quad_envelope L n pL pn nL J hJ
  refine ⟨B,mb,?_,hm⟩
  apply ae_all_iff.mpr;intro k
  have E := ae_all_iff.mpr (fun i:Fin n=>actual_cell_readout J k (L+i.val) (by omega))
  filter_upwards [E] with z h
  convert hb z k using 2
  exact sum_congr rfl fun i _=>h i

#print axioms actual_capped_quadrature
end KiwiLean.R007.BlockFourier
